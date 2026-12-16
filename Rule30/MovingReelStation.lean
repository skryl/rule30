import Rule30.MovingReelRound

/-! Program the western half once. The pins at 0, 1, 2 are all
computed on each return, with an unobserved and arbitrary eastern
continuation. Periodic programs admit periodic fields. -/
namespace Rule30.MovingReel
open CyclicScan
open Routing.Op
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

abbrev Program := Nat → Twin.Update
def idle : Program := fun _ => id

def Register.history (s : Register) (p : Program) (k : Nat) : Nat → Register
  | 0 => s
  | n+1 => (s.history p k n).advance (p (k+n))

def pile (p : Program) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => plate (p k) (pile p (k+1) n)

def supply (p : Program) (k : Nat) : Row := fun i =>
  if i<0 then pile p k ((-i).toNat/period+1) i else false

def install (p : Program) (s : Register) (e : Row) : Row :=
  assign (fun i => if i<0 then supply p 0 i else e i) 0 s.a s.b s.c

def Station (x : Row) (p : Program) (k : Nat) (s : Register) :=
  LeftEq x (supply p k) ∧ s.placed x

theorem pile.stable (p : Program) (k n m : Nat) :
    Pins (pile p k n) (period*min n m) (pile p k m) := by
  induction n generalizing k m with
  | zero => intro i u v;unfold period at u;omega
  | succ n ih =>
    cases m with
    | zero => intro i u v;unfold period at u;omega
    | succ m =>
      rw [pile,pile,show period*min (n+1) (m+1)=period+period*min n m by unfold period;omega]
      exact plate.same _ (ih (k+1) m)

theorem supply.load (p : Program) (k : Nat) :
    LeftEq (supply p k) (plate (p k) (supply p (k+1))) := by
  intro i l
  rw [supply,if_pos l,pile]
  have z : Pins (pile p (k+1) ((-i).toNat/period)) (period*((-i).toNat/period))
      (supply p (k+1)) := by
    intro j u v
    rw [supply,if_pos v]
    exact pile.stable p _ _ _ j (by unfold period at *;omega) v
  exact plate.same _ z i (by unfold period;omega) l

variable {x : Row} {s : Register} {p : Program} {k n d : Nat}

theorem install.station (p : Program) (s : Register) (e : Row) :
    Station (install p s e) p 0 s := by
  constructor
  · intro i l
    rw [install,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos l]
  have a := rawHolds (install p s e)
  simp [install,assign] at a
  exact a

theorem Station.ready (h : Station x p k s) :
    Prepared x (supply p (k+1)) s (p k) := ⟨h.1.trans (supply.load p k),h.2⟩

theorem Station.each (h : Station x p k s) (n : Nat) :
    Station (run x (period*n)) p (k+n) (s.history p k n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,Register.history]
    exact ih.ready.returns

theorem Station.replace (h : Station x p k s) (v : Register) :
    Station (assign x 0 v.a v.b v.c) p k v := by
  refine ⟨?_,(h.ready.assigned v).data⟩
  intro i l
  rw [assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.1 _ l]

theorem Station.read (h : Station x p 0 s) (k : Nat) :
    let u := s.history p 0 k
    run x (period*k) 0=u.c ∧ run x (period*k) 1=(!u.b) ∧ run x (period*k) 2=(!u.a) ∧
    run x (period*k+14) (-6)=rule u.a u.b u.c ∧
    run x (period*(k+1)) 2=(!(u.advance (p k)).a) := by
  obtain ⟨a,b,c⟩ := Register.cells (h.each k).2
  have w := (Register.cells (h.each (k+1)).2).2.2
  rw [Register.history,Nat.zero_add] at w
  rw [run_add]
  exact ⟨a,b,c,(h.each k).ready.result.1,w⟩

theorem Station.feedback (h : Station x idle 0 s) (k : Nat) :
    run x (period*(k+1)) 2=run x (period*k+14) (-6) := by
  obtain ⟨_,_,_,a,b⟩ := h.read k
  rw [b,a,idle,Register.advance_id,Register.next]
  exact Bool.not_not _

def Cyclic (p : Program) (n d : Nat) := 0<d ∧ ∀k,n≤k → p (k+d)=p k

theorem Cyclic.same (g : Cyclic p n d) : supply p (n+d)=supply p n := by
  have a (m k : Nat) (l : n≤k) : pile p (k+d) m=pile p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [pile,pile,show k+d+1=k+1+d by omega,ih _ (by omega),g.2 k l]
  funext i
  rw [supply,supply,a _ n (by omega)]

theorem Cyclic.west (g : Cyclic p n d) :
    ∃ u r : Nat,0<r ∧ ∀ s e,∀ i≤(-1:Int)-u,install p s e (i-r)=install p s e i := by
  let y := install p (datum (false,false)) (fun _ => false)
  have h : Station y p 0 (datum (false,false)) := install.station _ _ _
  have b := g.1
  have t := determines (r:=y) (a:=(-1:Int)-↑(period*(n+d)))
    (d:=period*d) (by unfold period;omega) (s:=period*n) (t:=period*(n+d))
    (by unfold period;omega) (by
      intro i l
      rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,(h.each (n+d)).1 _ (by omega),(h.each n).1 _ (by unfold period at *;omega),
        Nat.zero_add,Nat.zero_add,g.same]
      congr 1
      unfold period
      omega)
  obtain ⟨u,r,l,_,a⟩ := t.repeats
  refine ⟨period*(n+d)+u,r,l,?_⟩
  intro v e i m
  have w := a i (by omega)
  exact ((install.station p v e).1 _ (by omega)).trans ((h.1 _ (by omega)).symm.trans
    (w.trans ((h.1 _ (by omega)).trans ((install.station p v e).1 _ (by omega)).symm)))

theorem idle.cyclic : Cyclic idle 0 1 := ⟨by decide,fun _ _ => rfl⟩

end Rule30.MovingReel
