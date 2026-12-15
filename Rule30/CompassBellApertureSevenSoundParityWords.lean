import Rule30.CompassBellApertureSevenSoundParityUnique

/-! Every original bit is active. A change of one data bit,
including its companion in the balanced encoding, reverses
the alarm without changing the common receiver geometry. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open SparseTag (Bits)

private theorem inject {u v : Bits} (l : u.length=v.length) (e : Parity.tape u=Parity.tape v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => contradiction
    | cons c v =>
      have h := Nat.succ.inj l
      simp [Parity.tape,Parity.group] at e
      exact List.cons.injEq .. |>.mpr ⟨e.1,ih h e.2⟩

theorem recoverData (d : Nat) {u v : Bits} (l : u.length=v.length) (e : raw d u=raw d v) : u=v := by
  have g := congrArg Parity.Layers.read e
  rw [raw,raw,recover,recover,tape,tape] at g
  exact inject l (List.append_inj_left g (by rw [Parity.width,Parity.width,l]))

theorem distinct (d : Nat) {u v : Bits} (l : u.length=v.length)
    (e : time (raw d u)=time (raw d v) ∨ first (raw d u)=first (raw d v)) : u=v :=
  recoverData d l ((valid d u).unique (valid d v) (by rw [constant,constant,l]) e)

theorem readback (d : Nat) {u v : Bits} (l : u.length=v.length) (t : Nat)
    (e : run (code.row (raw d u)) t=run (code.row (raw d v)) t) : u=v := by
  rw [encoded,encoded] at e
  apply recoverData d l
  apply (valid d u).readback (valid d v) (t:=t) (by rw [constant,constant,l])
  intro i _
  rw [Ruler.frame,Ruler.frame,e]

private theorem reversed (r s : Bits) (b : Bool) :
    Parity.parity (r++b::s)=(!Parity.parity (r++(!b)::s)) := by
  induction r with
  | nil => cases b <;> simp [Parity.parity]
  | cons a r ih =>
    rw [List.cons_append,List.cons_append,Parity.parity,Parity.parity,ih]
    cases a <;> simp

theorem toggle (d : Nat) (r s : Bits) (b : Bool) :
    let x := raw d (r++b::s)
    let y := raw d (r++(!b)::s)
    (code.data x).length=(code.data y).length ∧
    visits x=visits y ∧
    (Two.alarm.eventually (code.row x) ↔ ¬Two.alarm.eventually (code.row y)) ∧
    time x≠time y ∧ first x≠first y := by
  have a : (r++b::s).length=(r++(!b)::s).length := by simp
  have l : visits (raw d (r++b::s))=visits (raw d (r++(!b)::s)) := by
    rw [constant,constant,a]
  have h : r++b::s≠r++(!b)::s := by simp
  dsimp only
  rw [(valid ..).footprint,(valid ..).footprint,l]
  refine ⟨rfl,rfl,?_,fun g => h (distinct d a (.inl g)),fun g => h (distinct d a (.inr g))⟩
  rw [((correct _ _).1.trans (correct _ _).2),((correct _ _).1.trans (correct _ _).2),reversed]
  simp

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
