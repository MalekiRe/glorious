# Covey

Covey (`covey/ecs/ecs.glorious`) is a statically typed Entity Component System written in Glorious. The entire application — component columns, resources, relations, queries, schedules, parallel groups, and task envelopes — is represented as a single static type.

## Covey vs. Bevy ECS: Factual Comparison

| Capability | Bevy ECS | Covey |
|---|---|---|
| **World storage representation** | Type-erased `TypeId`-indexed tables/archetypes resolved dynamically at runtime | Typed nested tuple `World<S>` of `Column<T>` and `Resource<T>`; all column and resource lookups resolve at compile time via `Get<T>` and `Holds<T>` |
| **Unregistered component / resource access** | Runtime panic or implicit lazy registration | Compile error (`does not implement Get<T>` / `Holds<T>`) |
| **Query aliasing (`(&mut T, &T)` or overlapping filters)** | Runtime panic on schedule/query initialization | Compile error (`SameRow`, `AComponentWrittenIsUsedOnceUnlessFiltersKeepItApart`) |
| **Parallel system access conflicts** | Resolved dynamically at runtime by the executor or panics on conflicting access | Checked at compile time across `parallel(...)` branches (`ApartAcross`, `BranchesApart`, `AloneIfExclusive`) |
| **Immutable components / resources** | Checked via runtime metadata or wrapper types | Checked at compile time via `Mutability` (`Immutable` does not implement `InPlace`) |
| **Mutable run conditions** | Allowed or guarded by convention | Rejected at compile time (`AConditionOnlyReads`) |
| **Duplicate components in bundles** | Runtime panic | Compile error (`AComponentIsGivenOnceInABundle`) |
| **Mutually exclusive component groups (`OneOf`)** | Not built into the type system | Compile error on conflicting bundles (`ABundleHoldsOneMemberOfEachOneOfGroup`); automatic eviction on runtime insertion |
| **Entity relations** | Built-in `Relationship` / `ChildOf` (1-to-many) without general typed joins | First-class typed `Relation` kinds (`OneToMany`, `OneToOne`, `ManyToMany`), `Acyclic`, `Cascading`, `Fragmenting`, `Relinked<R>`, automatic unlink on despawn, and bidirectional joins (`To<R, Q>`, `From<R, Q>`) with static join-aliasing checks |
| **Tuple / arity limits** | Hardcoded macro ceilings (e.g. `all_tuples!` up to 15–16 items) | Arbitrary arity via variadic `Tuple` / `nest` / `Apply` (no arity-capped proc macros) |
| **DAG schedule validation** | Runtime cycle / missing-node errors | Compile-time checks for duplicate node names (`ANodeNameIsGivenOnceInAGraph`), missing dependencies (`ANodeRunsAfterNodesOfItsGraph`), and static graph construction via `ready(...)` |
| **Multi-frame async tasks & remote bridges** | External async pools (`AsyncComputeTaskPool`) returning via channels/commands; no static access envelope | Built-in cooperative tasks (`bridge`, `until`, `waits`) retaining task-local state across frames, plus remote thread bridges checked at compile time against sync-point access envelopes (`ABridgeTouchesOnlyWhatItsSyncPointsEnvelopeHolds`) |
| **Reflection & live field editing** | Requires `#[derive(Reflect)]` proc macros and manual `app.register_type::<T>()` | Built-in compiler-synthesized `std::reflect::Reflect` for every struct/enum (zero derives); privacy-respecting by default with `unsafe` unchecked inspection for devtools (`covey/described.glorious`) |
| **Debugging, introspection, & live tooling** | External crates (`bevy_inspector_egui`, BRP) | Built-in `explain` (`SystemInfo`), `why_not` (exact query mismatch reason per entity), single-system `Stepper`, world snapshot/rewind/forking, change history, and a live MCP JSON-RPC server (`covey/mcp/`) |

---

## Core Architecture

### 1. Statically Typed Storage and Dispatch

Systems are plain functions whose parameters declare exact data access:
- `&Column<T>` / `&mut Column<T>` — direct column access
- `&mut Query<Q, Filter>` / `&mut Single<Q, Filter>` — filtered entity queries
- `Res<T>` / `ResMut<T>` / `Option<Res<T>>` — resources
- `Local<T>` — per-system persistent state
- `&mut Commands<S>` — deferred structural mutations

```rust
// Covey (Glorious)
fn integrate(positions: &mut Column<Position>, velocities: &Column<Velocity>) { ... }
fn wound(hit: &Hit, healths: &mut Column<Health>) { ... }
fn reap(healths: &Column<Health>, commands: &mut Commands<S>, ended: &mut Ended) { ... }

let app = App::new()
    .register<Position>()
    .register<Velocity>()
    .register<Health>()
    .insert_resource(Ended(0))
    .add_systems(Update, chain((integrate, run_if(friction, moving), bound)))
    .on<Hit>(chain((wound, reap)))
    .add_plugins(physics)
    .build();
```

Every `Get<T>`, `Holds<T>`, `Bundle<S>`, `Parameter`, `Fetch`, and `Dispatch` resolution happens at compile time. There are no `TypeId` hash-map lookups or dynamic component-ID indirections during system dispatch.

---

### 2. Compile-Time Error Suite

Covey includes 28 compile-fail tests (`covey/ui_*.glorious`) verifying that invalid ECS programs are rejected before execution:

- **Storage & registration:** `ui_missing_component`, `ui_plugin_missing_component`, `ui_required_unstored`, `ui_state_insert_resource`, `ui_missing_filter`
- **Query & borrow aliasing:** `ui_query_alias`, `ui_query_borrow`, `ui_single_alias`, `ui_world_borrow`, `ui_overlapping_filters`, `ui_overlapping_or`, `ui_default_filter_conflict`, `ui_impossible_filter_alias`, `ui_change_conflict`
- **Parallelism & scheduling:** `ui_parallel_conflict`, `ui_exclusive_parallel`, `ui_one_of_unshared_parallel`, `ui_duplicate_node`, `ui_missing_dependency`, `ui_mutable_condition`
- **Mutability & bundles:** `ui_immutable_write`, `ui_immutable_res_mut`, `ui_duplicate_bundle`, `ui_one_of_bundle`
- **Relations & bridges:** `ui_join_direct_alias`, `ui_join_nested_alias`, `ui_join_parallel_conflict`, `ui_link_write_query`, `ui_link_write_world`, `ui_cascade_cyclic`, `ui_bridge_outside_envelope`

Example rejected at compile time (`covey/ui_parallel_conflict.glorious`):

```rust
fn bump(value: &mut Single<(&mut Value,), ()>) { ... }
fn read(values: &mut Query<(&Value,), ()>) { ... }

// Compile error: `AComponentWrittenIsUsedOnceUnlessFiltersKeepItApart`
let app = App::new()
    .register<Value>()
    .add_systems(Update, parallel((bump, read)))
    .build();
```

Example rejected at compile time (`covey/ui_join_direct_alias.glorious`):

```rust
struct Partner
impl Relation for Partner { type Kind = OneToOne; }

// Compile error: `SameRow` (writing `Value` through both directions of a join)
fn system(q: &mut Query<(To<Partner, (&mut Value,)>, From<Partner, (&mut Value,)>), ()>) { ... }
```

---

### 3. Relations and Bidirectional Joins

Relations are declared as types implementing `Relation` with explicit cardinality (`OneToMany`, `OneToOne`, `ManyToMany`) and optional traits (`Acyclic`, `Fragmenting`, `Cascading`):

- Links are inserted via `to(relation, target)` and automatically unlinked on despawn (`Unlinks<S>`).
- Queries traverse relations in either direction using `To<R, Q>` and `From<R, Q>` and track link changes via `Relinked<R>`.
- Mutable writes through joins are checked statically to prevent aliasing the same target component across multiple paths (`AWriteThroughJoinsOfAListLeadsEachToItsOwnEntity`).

---

### 4. Tasks, Sync-Point Envelopes, and Remote Bridges

- **Cooperative tasks (`covey/tasks*.glorious`):** Tasks suspend across frame emits using `bridge` and `until` (retrying when a query such as `Single` is not yet valid), retain mutable task-local state between bridges, and execute at their exact position in the schedule.
- **Remote bridges (`covey/remote.glorious`):** External threads drive typed bridges into schedule sync points. Each bridge is checked at compile time to touch only components and resources declared in its sync point's envelope (`WithinEnvelope`), allowing disjoint bridges and systems to execute concurrently in the same parallel wave.

---

### 5. Introspection, Determinism, and Live MCP Server

- **Query diagnostics (`why_not`):** Given a system name and an entity, reports the exact missing component, filter, or tick condition that prevented the entity from matching (`WhyFill`, `WhyOnly`, `WhyAll`).
- **Execution inspection (`explain`, `Stepper`):** Enumerates systems, paths, and read/write `Touch` sets; steps one system or run condition at a time.
- **History, rewind, and speculative forks (`covey/devtools.glorious`):** Records per-frame state history, answers temporal queries (first frame and frame spans where a condition held), rewinds the world to prior snapshots, and forks isolated copies to test edits without mutating the live app.
- **Live MCP session (`covey/mcp/`, `covey/mcp_session.glorious`):** Exposes frame stepping, world/entity inspection, value explanations, pausing, and speculative forked runs over JSON-RPC to external tools and agents while the app runs.
