import Rule30.QueueDialDrainBoard

/-! Encoding uses the literal initial Queue tape and fixed west
and east backgrounds. The first two consecutive supplies delimit
the timing pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (Band table)
open Tower.Sentry.Canal
open Compass.Pulse (Word)

def leftPart : Word → Word
  | a::_::_::b::_::_::w => if a=b then [] else b::leftPart w
  | _ => []

def rightPart : Word → Word
  | _::b::_::u => b::rightPart u
  | _ => []

def split (w : Word) :=
  let xs := leftPart w
  (xs,rightPart (w.drop (6*xs.length+3*(pad xs.length+1))))

private theorem timingRead (xs : Word) (w : Word) :
    leftPart (timing xs++supply++supply++w)=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [timing,leftPart,ih,List.append_assoc] at * <;> exact ih

private theorem leftRead (xs ys : Word) (p : Nat) :
    leftPart (word xs (p+1) ys)=xs := by
  simpa only [word,copies,List.append_assoc]
    using timingRead xs (copies supply p ++ guards ys)

theorem parts (xs ys : Word) : split (input xs ys)=(xs,ys) := by
  have l : leftPart (input xs ys)=xs := by
    unfold input
    obtain ⟨p,h⟩ : ∃p,pad xs.length=p+1 := ⟨pad xs.length-1,by unfold pad;omega⟩
    rw [h,leftRead]
  have a : (timing xs ++ copies supply (pad xs.length+1)).length=
      6*xs.length+3*(pad xs.length+1) := by
    have e := size xs (pad xs.length) []
    simpa [word,guards,count] using e
  have b : rightPart (guards ys)=ys := by
    clear l
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [guards,rightPart,ih]
  rw [split]
  simp only [l]
  rw [input,word,←a,List.drop_left,b]

def extent (a : Band) := (Corridor.header a.T a.room+5).toNat
def patch (xs ys : Word) :=
  List.ofFn fun i:Fin (extent (band xs ys)) => board xs ys (1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := patch (split w).1 (split w).2

private theorem finite (a : Band) (ys : Word) (h : ys.length+a.d≤a.room)
    (i : Int) (hi : ↑(extent a)<i) : setAt a ys i=false := by
  unfold extent at hi
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=Corridor.header a.T a.room+↑k :=
    ⟨(i-Corridor.header a.T a.room).toNat,by omega⟩
  rw [top a ys h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 20<2^5)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem placed (xs ys : Word) : encoding.row (input xs ys)=board xs ys := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  generalize h : split (input xs ys) = z
  have e : z=(xs,ys) := h.symm.trans (parts xs ys)
  cases e

  dsimp only
  split
  · rw [wall_read]
    have q := west (band xs ys) ys (1-i-1).toNat
    rw [show (0:Int)-↑(1-i-1).toNat=i by omega] at q
    exact q.symm
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,show 1+↑(i-1).toNat=i by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l
  rw [board,finite _ _ (room ys xs) _ (by omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
