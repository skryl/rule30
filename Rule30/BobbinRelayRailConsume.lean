import Rule30.BobbinRelayRailBranch

/-!
A replayed gate controls the next new register. After L later register
writes the original two operands reappear. One tick later they fire an
OR in one actual Rule 30 cell. Changing just this cell at that later time
redirects the next new register, for every L and every intervening word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
open RingScan
set_option Elab.async false

def rowIn (u v : Bool) (f : Program) := row (input u v f)
def repeatAt (L : Nat) := date (width (L+1)) 3
def tick (L : Nat) := date (width (L+1)) 2
def point (L : Nat) : Int := ↑(tick L)-42

theorem since (L : Nat) :
    repeatAt L=time (L+1)+3*L ∧ tick L=repeatAt L+1 ∧ tick L<readout L := by
  have h : width (L+1)<2^width (L+1) := Nat.lt_two_pow_self
  have g : width (L+1)<width (L+2) := by unfold width;omega
  have a := (Rec.elapsed dark _ _ 2 (1+3*(L+1)) 0
    (by unfold width;omega) g (by unfold width;omega)).1
  rw [show 2+(1+3*(L+1))=3*(L+2) by omega] at a
  refine ⟨?_,?_,a⟩ <;> simp only [repeatAt,tick,time,date,width] at * <;> omega

theorem returnPair (u v : Bool) (f : Program) (L : Nat) :
    Stack.cells (rowIn u v f) (repeatAt L) (repeatAt L) 40=(u,v,false) := by
  have e (i : Nat) (l : i≤42) :
      run (rowIn u v f) (repeatAt L) (↑(repeatAt L)-↑i)=passes (input u v f) 3 i := by
    simpa only [rowIn,repeatAt,atTime,Cascade.frame,Int.zero_add] using
      observe (input u v f) (width (L+1)) 3 i (by unfold width;omega) (by unfold width;omega)
  rw [Stack.cells,e _ (by decide),e _ (by decide),e _ (by decide)]
  exact operands u v f

theorem fires (u v : Bool) (f : Program) (L : Nat) :
    run (rowIn u v f) (tick L) (point L)=(u || v) := by
  have e := Stack.consumes (rowIn u v f) (repeatAt L) (repeatAt L) 40
  rw [returnPair,Stack.result] at e
  rw [point,(since L).2.1,
    show (↑(repeatAt L+1 : Nat)-42 : Int)=↑(repeatAt L)-↑(40+1 : Nat) by omega,e]
  simp [Stack.gate]

theorem written (u v : Bool) (f : Program) (L : Nat) :
    monitor (rowIn u v f) (L+2) (readout L)=bits (carry f (u || v) L) := by
  rw [monitor,rowIn,readout,single _ _ _ (by decide),single _ _ _ (by decide),
    single _ _ _ (by decide)]
  rw [show 36*(L+2)=pos L by unfold pos;omega]
  exact ordinary _ _ _ _

theorem uses (u v : Bool) (f : Program) (L : Nat) :
    monitor (rowIn u v f) (L+2) (readout L)=
      bits (carry f (run (rowIn u v f) (tick L) (point L)) L) := by
  rw [fires,written]

def trial (x : Row) (L : Nat) (b : Bool) := Rec.trial x (tick L) (point L) b

theorem place (x : Tape) (L r : Nat) (b : Bool) (l : r<36) :
    run (trial (row x) L b) (readout L-tick L) (site (L+2) r)=
      passes (replace (passes x 2) 42 b) (1+3*(L+1)) (pos L+r) := by
  have eq (i : Nat) (hi : i<width (L+1)) :
      Rec.edited x 42 (tick L) b i=replace (passes x 2) 42 b i := by
    rw [Rec.edited,replace,replace,tick,observe _ _ _ _ (by unfold width;omega) hi]
  have h : pos L+r<width (L+1) := by unfold pos width;omega
  have e := (Rec.elapsed (Rec.edited x 42 (tick L) b) (width (L+1)) (width (L+2))
    2 (1+3*(L+1)) _ (by unfold width;omega) (by unfold width;omega) h).2
  rw [show 2+(1+3*(L+1))=3*(L+2) by omega] at e
  rw [site,show 36*(L+2)=pos L by unfold pos;omega]
  exact (Rec.placed x 42 _ b _ _ (Nat.le_of_lt (since L).2.2)).symm.trans
    (e.trans (Rec.equalPasses eq _ _ h))

theorem changed (u v b : Bool) (f : Program) (L : Nat) :
    monitor (trial (rowIn u v f) L b) (L+2) (readout L-tick L)=bits (carry f b L) := by
  rw [monitor,rowIn,place _ _ _ _ (by decide),place _ _ _ _ (by decide),
    place _ _ _ _ (by decide)]
  exact edited _ _ _ _ _

def flipped (x : Row) (L : Nat) := trial x L (!run x (tick L) (point L))

theorem singleSite (x : Row) (L : Nat) (i : Int) :
    flipped x L i≠run x (tick L) i ↔ i=point L := by
  by_cases e : i=point L
  · subst i;simp [flipped,trial,Rec.trial]
  simp [flipped,trial,Rec.trial,e]

theorem essential (u v : Bool) (f : Program) (L : Nat) :
    monitor (flipped (rowIn u v f) L) (L+2) (readout L-tick L) ≠
    monitor (rowIn u v f) (L+2) (readout L) := by
  rw [flipped,changed,uses]
  intro eq
  have h := retained _ _ _ _ (separate _ _ eq)
  exact (Bool.not_eq_self _).mp h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
