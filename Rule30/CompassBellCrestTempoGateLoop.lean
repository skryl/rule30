import Rule30.CompassBellCrestTempoGateStream
import Rule30.Crossing.Tail

/-! An arbitrary periodic tape drives the same conditional gate forever.
The initial left tail is periodic for both initial control bits. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stream
open PhaseReader (front)
open PhaseReader.Tail (Return)

variable {x : Row} {j : Int} {s : Bool} {p : Program}

theorem Feed.asked (h : Feed x j s p) : Stock.asked x j ↔ x (j+8)=true := h.packet.uses

theorem Feed.tests (h : Feed x j s p) :
    Stock.asked (run x 9) (j-7) ↔ ¬(Stock.asked x j ∧ x (j-1)=true) := by
  rw [h.asked,h.next.asked,signal h.1,signal h.next.1,h.packet.literal]
  cases s <;> cases p 0 <;> decide

theorem Feed.follow (h : Feed x j s p) (a : Bool) (hs : s=true) (ha : p 0=a) :
    let n := if a then 2 else 1
    Stock.asked x j ∧ Stock.asked (run x (9*n)) (j-7*↑n) ∧
      (∀k,0<k → k<n → ¬Stock.asked (run x (9*k)) (j-7*↑k)) := by
  have c (k : Nat) :
      Stock.asked (run x (9*k)) (j-7*↑k) ↔ state s p k=true := by
    rw [(h.forever k).asked,signal (h.forever k).1]
  refine ⟨h.asked.mpr ((signal h.1).trans hs),?_,?_⟩
  · rw [c]
    subst a
    subst s
    cases e : p 0 <;> simp [state,nand,e]
  intro k lo hi
  have g : a=true ∧ k=1 := by
    cases a <;> simp at hi ⊢ <;> omega
  rw [c,g.2,state,state,hs,ha,g.1]
  decide

def jump (x : Row) (j : Int) := if x (j-1) then 2 else 1
def NextTest (x : Row) (j : Int) (n : Nat) :=
  Stock.asked x j ∧ Stock.asked (run x (9*n)) (j-7*↑n) ∧
    ∀k,0<k → k<n → ¬Stock.asked (run x (9*k)) (j-7*↑k)

theorem Feed.fresh (h : Feed x j s p) (a : Stock.asked x j) : NextTest x j (jump x j) := by
  rw [jump,h.packet.literal]
  exact h.follow _ ((signal h.1).symm.trans (h.asked.mp a)) rfl

def change (p : Program) : Program := fun n => if n=0 then !(p 0) else p n

theorem Feed.flip (h : Feed x j s p) :
    Feed (Five.Stock.flip x (j-1)) j s (change p) := by
  have e : rest (change p)=rest p := by
    funext i
    simp only [rest,drop,change,if_neg (show 1+i≠0 by omega)]
  refine ⟨h.packet.command.1,?_⟩
  intro i hi
  rw [unfoldRow _ _ _ hi,e,show change p 0=(!(p 0)) by rfl]
  exact h.packet.command.2 _ hi

theorem Feed.choice (h : Feed x j s p) (a : Stock.asked x j) :
    NextTest x j (jump x j) ∧ NextTest (Five.Stock.flip x (j-1)) j (3-jump x j) := by
  have r := h.flip
  have u : Stock.asked (Five.Stock.flip x (j-1)) j := by
    rw [r.asked,signal r.1]
    exact (signal h.1).symm.trans (h.asked.mp a)
  have e : 3-jump x j=jump (Five.Stock.flip x (j-1)) j := by
    rw [jump,jump,Five.Stock.flip,if_pos rfl]
    cases x (j-1) <;> decide
  rw [e]
  exact ⟨h.fresh a,r.fresh u⟩

def atTest (x : Row) (j : Int) (k : Nat) := run x (9*k) (j-7*↑k-1)

theorem Feed.payload (h : Feed x j s p) (a : Stock.asked x j) :
    let y := Five.Stock.flip x (j-1)
    NextTest x j (jump x j) ∧ NextTest y j (3-jump x j) ∧
      atTest x j (jump x j)=p (jump x j) ∧
      atTest y j (3-jump x j)=p (3-jump x j) := by
  have g := h.choice a
  refine ⟨g.1,g.2,(h.forever _).packet.literal,?_⟩
  exact (h.flip.forever _).packet.literal.trans
    (show change p (3-jump x j)=_ by rw [change,if_neg (by unfold jump;split <;> decide)])

theorem returns (s : Bool) {k : Nat} (h : drop p k=p) :
    Return (seed p s) 0 (9*k) (16*k) := by
  intro i hi
  have f := (ready s p).forever k
  rw [h] at f
  rw [front,front,run,Int.natCast_zero,Int.add_zero,
    show i-↑(16*k)+↑(9*k)=i+(-7*↑k) by omega,
    f.2 _ (by omega),show 0-7*↑k=0+(-7*↑k) by omega,translate,seed,if_pos hi]

theorem zeroEast (p : Program) (s : Bool) (i : Int) (hi : 10≤i) :
    seed p s i=false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (show word s<2^i.toNat from
    Nat.lt_of_lt_of_le (advance (Phase.start s)).1 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tails {k : Nat} (l : 0<k) (h : drop p k=p) :
    ∃cut period : Nat,16*k≤cut ∧ 0<period ∧ cut+period≤16*k+2^(18*k) ∧
      ∀s,(∀i : Int,i≤ -(cut:Int) → seed p s (i-period)=seed p s i ∧
             seed p s i=seed p false i) ∧ (∀i : Int,10≤i → seed p s i=false) := by
  obtain ⟨a,b,lt,le,eq⟩ := PhaseReader.Tail.periodic (returns false h) (by omega)
  rw [show PhaseReader.Tail.size 0 (9*k) (16*k)=18*k by unfold PhaseReader.Tail.size;omega] at le
  refine ⟨16*k+a,b-a,by omega,by omega,by omega,fun s => ⟨?_,zeroEast p s⟩⟩
  intro i hi
  have g (s : Bool) (u : Int) (hu : u<0) : seed p s u=seed p false u := by
    rw [seed,seed,if_pos hu,if_pos hu]
  refine ⟨?_,g _ _ (by omega)⟩
  rw [g s _ (by omega),g s _ (by omega)]
  have e := eq (-↑(16*k)-↑a-i).toNat
  rw [show -↑(16*k)-↑a-↑(-↑(16*k)-↑a-i).toNat=i by omega,
    show -↑(16*k)-↑b-↑(-↑(16*k)-↑a-i).toNat=i-↑(b-a) by omega] at e
  exact e.symm

def tape (w : List Bool) : Program := fun i => w[i%w.length]?.getD false

theorem cycle (w : List Bool) : drop (tape w) w.length=tape w := by
  funext i
  rw [drop,tape,tape,Nat.add_mod_left]

theorem physical (w : List Bool) (s : Bool) (n : Nat) :
    let y := run (seed (tape w) s) (9*n)
    let j := 0-7*(↑n:Int)
    y (j-1)=tape w n ∧ y (j+8)=state s (tape w) n ∧
      (Stock.asked y j ↔ y (j+8)=true) ∧
      (Stock.asked (run y 9) (j-7) ↔ ¬(Stock.asked y j ∧ y (j-1)=true)) := by
  have h := (ready s (tape w)).forever n
  exact ⟨h.packet.literal,signal h.1,h.asked,h.tests⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stream
