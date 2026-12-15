import Rule30.TwoRenewCompareClock

/-!
A one-bit change inside any comparison, with agreement of the
entire preparation and continuation as device programs.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (Device)

def Splice (d e : Device) (k : Nat) (side bit : Bool) :=
  ∃ u v : Device, u.cost=k ∧ d=u.seq ((loadBit side bit).seq v) ∧
      e=u.seq ((loadBit side (!bit)).seq v)

private theorem assoc (u v w : Device) :
    (u.seq v).seq w=u.seq (v.seq w) := by
  unfold Device.seq
  simp only [List.append_assoc]

private theorem done (u : Device) : u.seq Device.skip=u := by
  cases u
  simp [Device.seq,Device.skip]

variable {d e : Device} {k : Nat} {s c : Bool}

theorem Splice.later (h : Splice d e k s c) (w : Device) :
    Splice (d.seq w) (e.seq w) k s c := by
  obtain ⟨u,v,g,rfl,rfl⟩ := h
  exact ⟨u,v.seq w,g,by rw [assoc,assoc],by rw [assoc,assoc]⟩

theorem Splice.earlier (h : Splice d e k s c) (w : Device) :
    Splice (w.seq d) (w.seq e) (w.cost+k) s c := by
  obtain ⟨u,v,g,rfl,rfl⟩ := h
  exact ⟨w.seq u,v,by rw [Device.cost_seq,g],(assoc _ _ _).symm,(assoc _ _ _).symm⟩

def reverseIf (change bit : Bool) := if change then !bit else bit
def select (side a b : Bool) := if side then b else a
def offset (side : Bool) := if side then 6 else 2

theorem splice_bit (a b side : Bool) :
    Splice (bitGate a b) (bitGate (reverseIf (!side) a) (reverseIf side b))
      (offset side) side (select side a b) := by
  cases side
  · exact ⟨op 0,loadBit true b,rfl,rfl,rfl⟩
  refine ⟨(op 0).seq (loadBit false a),Device.skip,?_,?_,?_⟩
  · rw [Device.cost_seq,load_cost];rfl
  · rw [done,assoc];rfl
  rw [done,assoc];rfl

def toggleIf (change : Bool) (a j : Nat) := if change then a ^^^ (2^j) else a

theorem equal_other (ch : Bool) (a : Nat) {i j : Nat} (h : i≠j) :
    (toggleIf ch a j).testBit i=a.testBit i := by
  cases ch
  · rfl
  simp [toggleIf,Nat.testBit_xor,Nat.testBit_two_pow,h,Ne.symm h]

theorem equal_here (ch : Bool) (a j : Nat) :
    (toggleIf ch a j).testBit j=reverseIf ch (a.testBit j) := by
  cases ch
  · rfl
  simp [toggleIf,Nat.testBit_xor,Nat.testBit_two_pow,reverseIf]

theorem low_word (s : Bool) (a b : Nat) {n j : Nat} (l : n≤j) :
    word (toggleIf (!s) a j) (toggleIf s b j) n=word a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih (by omega),equal_other _ _ (by omega),equal_other _ _ (by omega)]

theorem splice_word (s : Bool) (a b : Nat) {n j : Nat} (l : j<n) :
    Splice (word a b n) (word (toggleIf (!s) a j) (toggleIf s b j) n)
      (10*j+offset s) s (select s (a.testBit j) (b.testBit j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [word,word]
    by_cases e : j=n
    · subst n
      rw [low_word _ _ _ (Nat.le_refl _),equal_here,equal_here,←cost a b j]
      exact (splice_bit _ _ _).earlier _
    rw [equal_other _ _ (by omega),equal_other _ _ (by omega)]
    exact (ih (by omega)).later _

def replace (f : Values) (ch : Bool) (i j : Nat) : Values :=
  fun k => if k=i then toggleIf ch (f k) j else f k

def address (n i j : Nat) (s : Bool) := stride n*i+(10*j+offset s)

theorem lower (n : Nat) (f g : Values) (s : Bool) (i j : Nat) {k : Nat} (l : k≤i) :
    batch n (replace f (!s) i j) (replace g s i j) k=batch n f g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batch,batch,ih (by omega)]
    simp [replace,show k≠i by omega]

theorem splice (n : Nat) (f g : Values) (s : Bool) {m i j : Nat} (p : i<m) (l : j<n) :
    Splice (batch n f g m) (batch n (replace f (!s) i j) (replace g s i j) m)
      (address n i j s) s (select s ((f i).testBit j) ((g i).testBit j)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [batch,batch]
    by_cases e : i=m
    · subst m
      rw [lower _ _ _ _ _ _ (Nat.le_refl _),address,←batch_cost n f g i]
      simp only [replace,if_true,compareAt]
      exact ((splice_word s _ _ l).later finish).earlier _
    have u : replace f (!s) i j m=f m := if_neg (by omega)
    have v : replace g s i j m=g m := if_neg (by omega)
    rw [u,v]
    exact (ih (by omega)).later _

end Rule30.Two.Renewal.Compare
