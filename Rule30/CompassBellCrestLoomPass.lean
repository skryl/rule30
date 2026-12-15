import Rule30.CompassBellCrestLoomPair

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def row (h : Nat) (xs : Data) := xs.flatMap (pair h)
def tape (h : Nat) (xs : Data) (u : Word) := row h xs++body u
def cell (h : Nat) (a : Bool×Bool) := wait (depth h)++a::wait (depth h+1)
def batch (h : Nat) (xs : Data) := xs.flatMap (fun p => cell h (digit p))
def trace : Nat → Data → Nat → Letters
  | 0,_,_ => []
  | h+1,xs,n => batch (h+1) xs++wait n++trace h (down xs) (2*n)

variable {h j n : Nat} {p : Nat×Nat} {xs : Data} {u : Word}

theorem rowSize (h : Nat) (xs : Data) :
    (row h xs).length=8*(stride h*xs.length) := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih =>
    change (pair h p++row h xs).length=_
    rw [List.length_append,pairSize,ih,List.length_cons,Nat.mul_succ];omega

theorem tapeSize (h : Nat) (xs : Data) (u : Word) :
    (tape h xs u).length=8*(stride h*xs.length+u.length) := by
  rw [tape,List.length_append,rowSize,bodySize];omega

theorem cellSize (h : Nat) (a : Bool×Bool) : (cell (h+1) a).length=stride (h+1) := by
  rw [cell,List.length_append,List.length_cons,wait,wait,List.length_replicate,
    List.length_replicate,stride];omega

theorem batchSize (h : Nat) (xs : Data) :
    (batch (h+1) xs).length=stride (h+1)*xs.length := by
  induction xs with
  | nil => simp [batch]
  | cons p xs ih =>
    change (cell (h+1) (digit p)++batch (h+1) xs).length=_
    rw [List.length_append,cellSize,ih,List.length_cons,Nat.mul_succ];omega

theorem again (h : Nat) (e : Tied xs) (u : Word) :
    Trip (tape (h+1) xs u) (8*(stride (h+1)*xs.length+u.length))
      (tape h (down xs) (Split.grow u)) := by
  have b : Block start start (row (h+1) xs) (row h (down xs)) := by
    induction xs with
    | nil => exact stay _
    | cons p xs ih =>
      exact (transfer h (e p (by simp))).append (ih (fun a l => e _ (by simp [l])))
  rw [←tapeSize]
  exact trip (b.append (growing u))

theorem lastPass (xs : Data) (u : Word) :
    Trip (tape 0 xs u) (8*(stride 0*xs.length+u.length)) (tape 0 xs (Split.grow u)) := by
  have b : Block start start (row 0 xs) (row 0 xs) := by
    induction xs with
    | nil => exact stay _
    | cons p xs ih => exact (fixed p).append ih
  rw [←tapeSize]
  exact trip (b.append (growing u))

theorem finish (xs : Data) (u : Word) (e : 0<u.length) (n : Nat) :
    ∃ k≥n,∃ v,Trip (tape 0 xs u) k (tape 0 xs v) ∧ n<v.length := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,u,⟨rfl,fun _ l => by omega⟩,e⟩
  | succ n ih =>
    obtain ⟨k,l,v,p,q⟩ := ih
    exact ⟨_,by omega,_,p.join (lastPass xs v),by rw [Split.growth];omega⟩

theorem cellFlat (h : Nat) (e : even p) : Flat (cell h (digit p)) := by
  apply (idleFlat _).join
  intro z q
  rcases List.mem_cons.mp q with rfl|l
  · unfold digit high;dsimp only;rw [show p.1%2=p.2%2 from e]
  exact idleFlat _ z l

theorem inspect (h : Nat) (xs : Data) :
    (Tied xs ∧ Flat (batch (h+1) xs)) ∨
    ∃k b, Event (batch (h+1) xs) k b ∧ Cut start (row (h+1) xs) (8*k+5) := by
  induction xs with
  | nil => exact .inl ⟨by simp [Tied],fun _ l => by contradiction⟩
  | cons p xs ih =>
    by_cases q : even p
    · rcases ih with ⟨l,g⟩|⟨k,b,f,c⟩
      · exact .inl ⟨fun z r => (List.mem_cons.mp r).elim (fun eq => eq.symm ▸ q)
          (l z),(cellFlat _ q).join g⟩
      have w := f.prepend (cellFlat (h+1) q)
      have v := c.prepend (transfer h q)
      rw [cellSize] at w
      rw [pairSize,show 8*stride (h+1)+(8*k+5)=8*(stride (h+1)+k)+5 by omega] at v
      exact .inr ⟨_,_,w,v⟩
    have l : digit p=(high p,!high p) := by
      unfold digit high
      unfold even at q
      by_cases r : p.1%2=1
      · rw [decide_eq_true r,decide_eq_false (by omega)];rfl
      rw [decide_eq_false r,decide_eq_true (by omega)];rfl
    refine .inr ⟨_,high p,?_,(fires h q).append (row _ xs)⟩
    apply Event.append (u:=cell (h+1) (digit p)) (v:=batch (h+1) xs)
    exact ⟨_,_,by rw [cell,l],idleFlat _,List.length_replicate⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
