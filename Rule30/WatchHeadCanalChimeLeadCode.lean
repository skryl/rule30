import Rule30.WatchHeadCanalChimeLeadClock

/-! One total finite-patch installer. The inverse depth depends
on the prefix and its length only. The two payloads choose
different target rows for inversion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Compass.Pulse (Word)

def budget (v : Word) := 2048*(span v.dropLast+85*2^v.dropLast.length)+896
def payload (v : Word) := v.getLast?.getD false

def code : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data v := List.ofFn fun i : Fin (width (budget v)) =>
    assembled (budget v) (payload v) (1+↑i.val)

theorem time (xs : List Letter) (a : Bool) :
    budget (input xs a)=stage xs ∧ payload (input xs a)=a := by
  rw [budget,input,List.dropLast_concat,payload,List.getLast?_append]
  exact ⟨rfl,rfl⟩

private theorem zeroTail (n : Nat) : (⟨[false],by decide⟩ : Period).read n=false := by simp [Period.read]

theorem installed (v : Word) : code.row v=assembled (budget v) (payload v) := by
  let t := budget v
  let a := payload v
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases l : i<1
  · rw [if_pos l,wall_read,show (1-i-1).toNat=(0-i).toNat by omega]
    have h := west t a (0-i).toNat
    rw [show (0:Int)-↑(0-i).toNat=i by omega] at h
    exact h.symm
  rw [if_neg l]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn] at g
  have h := right t a 0 (by omega) i (by rw [order];unfold t;omega)
  rw [run] at h
  unfold t a at h
  rw [h]
  exact zeroTail _

theorem place (xs : List Letter) (a : Bool) : code.row (input xs a)=physical xs a := by
  rw [installed,(time xs a).1,(time xs a).2]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
