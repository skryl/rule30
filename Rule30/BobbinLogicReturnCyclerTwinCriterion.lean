import Rule30.BobbinLogicReturnCyclerTwinCycle

/-!
A sufficient finite test for autonomous binary-source observation
of halting by an arbitrary time. The controls are a parameter,
and no passing family is supplied here.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

variable {σ : Type} (m : Machine σ) (test : Test σ) (c : Phase σ → Control)

def side : Phase σ → Bool
  | .head _ _ => true
  | _ => false

def site (s : Phase σ) :=
  ∀r : Fin 3, let i : Digit := ⟨r.val,by omega⟩
    Twin.Check (side s) (code m test s i) i (c s) (c (nextPhase m s i))

def batch (s : σ) :=
  (∀b,site m test c (.head s b)) ∧ (∀b d,site m test c (.save s b d)) ∧
    site m test c (.take s)

theorem certified (a : ∀s, batch m test c s) :
    Certified (code m test) (nextPhase m) side c := by
  intro s r e
  refine ⟨?_,?_⟩
  · cases s <;> rw [nextPhase]
    · split <;> rfl
    · rfl
    · rfl
  · cases s with
    | head s b => exact (a s).1 b ⟨r.val,e⟩
    | save s b d => exact (a s).2.1 b d ⟨r.val,e⟩
    | take s => exact (a s).2.2 ⟨r.val,e⟩

theorem small (v : List Bool) : Low (peek v) := by
  cases v with
  | nil => exact (by unfold Low;decide : Low 0)
  | cons b v => exact (show ∀ d, Low (digit d) by unfold Low;decide) b

theorem localPath (a : Config σ) (n : Nat) :
    let d := run m a n
    ∃ rs, (∀r∈rs,Low r) ∧
      Walk (code m test) (nextPhase m) (.take a.state)
        (encode (a.head::a.east)) (encode a.west) rs (atHead d)
        (encode d.west) (encode d.east) (244*n+48) := by
  induction n with
  | zero =>
    refine ⟨[digit a.head],?_,initial m test a⟩
    intro r e
    rw [List.mem_singleton] at e
    rw [e]
    exact small (a.head::a.east)
  | succ n ih =>
    obtain ⟨rs,l,h⟩ := ih
    refine ⟨rs++probes (run m a n),?_,?_⟩
    · intro r e
      rcases List.mem_append.mp e with j|j
      · exact l r j
      simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl | rfl <;> exact small _
    · rw [run,show 244*(n+1)+48=244*n+48+244 by omega]
      exact h.append (twice m test _)

theorem watch (a : ∀s, batch m test c s) (s : σ) (b : Bool) (west east : List Bool) (n : Nat) :
    let w := start (c (.take s)) b west east
    let d := run m ⟨s,b,west,east⟩ n
    (line source w (stamp w (244*n+91)))[2]?=some (test d.state d.head) := by
  let z : Config σ := ⟨s,b,west,east⟩
  obtain ⟨rs,l,h⟩ := localPath m test z n
  rw [unpack (run m z n).west] at h
  have g := (certified m test c a).binary h l (small _)
  rw [show 244*n+48+43=244*n+91 by omega,atHead,output] at g
  exact g

def passes (p : Table σ) (u : Phase (Option σ) → Control) :=
  batch (total p) (report p) u none ∧ ∀ s, batch (total p) (report p) u (some s)

instance {n : Nat} (p : Table (Fin n)) (u : Phase (Option (Fin n)) → Control) :
    Decidable (passes p u) := by unfold passes batch site; infer_instance

theorem unbounded {p : Table σ} {u : Phase (Option σ) → Control} (ok : passes p u)
    (s : σ) (b : Bool) (west east : List Bool) (n : Nat) :
    let w := start (u (.take (some s))) b west east
    (line source w (stamp w (244*n+91)))[2]?=some true ↔
      HaltsBy p ⟨s,b,west,east⟩ n := by
  have a : ∀s, batch (total p) (report p) u s := by
    rintro (_|s)
    · exact ok.1
    · exact ok.2 s
  dsimp only
  rw [watch _ _ _ a (some s) b west east n,Option.some.injEq]
  exact correct p ⟨s,b,west,east⟩ n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing
