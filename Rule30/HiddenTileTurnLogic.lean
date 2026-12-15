import Rule30.HiddenTileTurnCode

/-! All unary transitions, parity, and an exact criterion for a
one-cell intervention to affect the stationary detector. -/
namespace Rule30.HiddenTile.Turn
open Register (detector)
open Restart (Bits)

def describe (f : Bool → Bool) : Command := ⟨f false ^^ f true, f false⟩

theorem universal (f : Bool → Bool) (b : Bool) : (describe f).action b=f b := by
  unfold describe Command.action
  cases b <;> cases q : f false <;> cases r : f true <;> decide

def program (f : Bool → Bool → Bool) (w : Bits) :=
  w.map (fun v => describe (fun b => f b v))

theorem evaluate (f : Bool → Bool → Bool) (w : Bits) (b : Bool) :
    applyAll b (program f w)=w.foldl f b := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    rw [program,List.map_cons,applyAll,universal,List.foldl_cons]
    exact ih _

theorem automatic (f : Bool → Bool → Bool) (w : Bits) (b : Bool) (s : Nat) :
    detector.fires (run ((code (program f)).row (b::w)) s) ↔
    s=read w.length ∧ w.foldl f b=true := by
  rw [correct,evaluate,program,List.length_map]

theorem parity (w : Bits) (b : Bool) :
    detector.eventually ((code (program Bool.xor)).row (b::w)) ↔
    (b.toNat+w.count true)%2=1 := by
  rw [eventually,evaluate]
  induction w generalizing b with
  | nil => cases b <;> decide
  | cons c w ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    cases c <;> cases b <;> simp <;> omega

def raw : Bits → List Command
  | k::f::w => ⟨k,f⟩::raw w
  | _ => []

theorem separation (k f b : Bool) (v : Bits) (i : Int)
    (l : i<first ((raw v).length+1)-16) :
    (code raw).row (b::k::f::v) i=(code raw).row (b::false::false::v) i := by
  have h := initial raw (k::f::v) b
  have g := initial raw (false::false::v) b
  rw [raw,List.length_cons] at h g
  unfold first at l
  rw [h.2 _ (by rw [List.length_cons];omega),g.2 _ (by rw [List.length_cons];omega),
    chain,chain,List.length_cons,List.length_cons]
  exact independent _ _ _ _ i l

theorem sensitivity (rs : List Command) (b : Bool) :
    applyAll b rs≠applyAll (!b) rs ↔ ∀ a∈rs, a.keep=true := by
  induction rs generalizing b with
  | nil => cases b <;> simp [applyAll]
  | cons a rs ih =>
    obtain ⟨k,f⟩ := a
    rw [applyAll,applyAll,List.forall_mem_cons]
    cases k
    · simp [Command.action]
    rw [show (Command.mk true f).action (!b)=(!(Command.mk true f).action b) by
      cases b <;> cases f <;> decide,ih]
    simp

theorem pivotal {x : Row} {n : Nat} {b : Bool} {as rs : List Command}
    (h : State x n b (as++rs)) (m : margin rs.length≤n) :
    let t := duration as.length
    let j := origin n rs.length
    let z := run x t
    let r := report n (duration rs.length)
    (¬(detector.fires (run z r) ↔
      detector.fires (run (Register.set z j (!(z j))) r))) ↔
      ∀ a∈rs, a.keep=true := by
  dsimp only
  rw [(across as h).correct m,h.diagnostic as m,h.exposed as,←sensitivity rs (applyAll b as)]
  cases applyAll (applyAll b as) rs <;> cases applyAll (!(applyAll b as)) rs <;> simp

end Rule30.HiddenTile.Turn
