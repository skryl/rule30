import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth

/-! Start the returning program with C high, and all western
memory blank. At each doubled epoch a first new one exists.
It lies strictly farther west, in the moving register frame,
than the one at the previous epoch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
open Carrier (ray)

def program (a b : Bool) := install (-26) (code a b true) (fun _ => false)

def atDepth (d : Nat) : Int := -26-↑d

structure Record (x : Row) (p d : Nat) : Prop where
  pos : 0<d
  change : Bridge.east x p (atDepth d)=true
  still : Fix x p (atDepth d)

variable {a b : Bool} {x : Row} {p d e : Nat}

theorem loaded (a b : Bool) : Ready (program a b) a b true :=
  load _ _ _

theorem west (a b : Bool) (i : Int) (l : i< -26) : program a b i=false := by
  rw [program,install,if_neg (by omega)]

theorem high (a b : Bool) : program a b (-25)=true :=
  (loaded a b 1).trans (layout a b true).2.1

theorem blank (a b : Bool) (t : Nat) (i : Int) (l : i< -26) :
    ray (program a b) t i=false := by
  induction t generalizing i with
  | zero => simpa [ray,Rule30.run] using west a b i l
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
    rfl

theorem trace (a b : Bool) (t : Nat) :
    ray (program a b) t (-26)=true ∧ ray (program a b) t (-25)=true := by
  induction t with
  | zero => simpa [ray,Rule30.run] using And.intro (data (loaded a b)) (high a b)
  | succ t ih =>
    obtain ⟨g,h⟩ := ih
    rw [Carrier.advance,Carrier.advance,blank _ _ _ _ (by decide),
      blank _ _ _ (-26-1) (by decide),blank _ _ _ (-25-2) (by decide),g,h]
    simp [localRule]

theorem far (a b : Bool) (p : Nat) :
    Bridge.east (program a b) p (atDepth (2*p))=true := by
  rw [Bridge.east,Order.shift,atDepth,show 2*↑p+(-26-↑(2*p:Nat))= -26 by omega]
  exact (trace a b p).1

theorem first {y : Row} (n : Nat) (u : 0<n) (v : y (atDepth n)=true) :
    ∃d : Nat,0<d ∧ d≤n ∧ y (atDepth d)=true ∧
      ∀r : Nat,0<r → r<d → y (atDepth r)=false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : ∃r : Nat,0<r ∧ r<n ∧ y (atDepth r)=true
    · obtain ⟨r,l,h,q⟩ := g
      obtain ⟨d,m,s,f,t⟩ := ih r h l q
      exact ⟨d,m,by omega,f,t⟩
    refine ⟨n,u,Nat.le_refl _,v,?_⟩
    intro r l b
    cases h : y (atDepth r) with
    | false => rfl
    | true => exact False.elim (g ⟨r,l,b,h⟩)

theorem existsRecord (a b : Bool) (k : Nat) :
    ∃d : Nat,k<d ∧ d≤2*period k ∧ Record (program a b) (period k) d := by
  have r := memory (loaded a b) k
  have g := positive k
  obtain ⟨d,l,q,v,h⟩ := first (2*period k) (by omega) (far a b (period k))
  have e : k<d := by
    by_cases e : k<d
    · exact e
    rw [r _ (by unfold atDepth;omega),west a b _ (by unfold atDepth;omega)] at v
    contradiction
  refine ⟨d,e,q,l,v,?_⟩
  intro i t
  by_cases f : -26≤i
  · exact r i (by omega)
  unfold atDepth at t
  have m := h (-26-i).toNat (by omega) (by omega)
  rw [show atDepth (-26-i).toNat=i by unfold atDepth;omega] at m
  exact m.trans (west a b i (by omega)).symm

theorem deeper (r : Record (program a b) p d)
    (s : Record (program a b) (p+p) e) : d<e := by
  by_cases h : d<e
  · exact h
  have g := s.change
  have v := s.pos
  rw [twice r.still _ (by unfold atDepth;omega),west a b _ (by unfold atDepth;omega)] at g
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
