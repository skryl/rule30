import Rule30.CompassQueueFlareAnchorRead

/-! A twelve-site patch between a fixed period-143 western background and an eastern zero tail. The two source operands occupy fixed independent locations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

def base (q : Nat) : Row := fun y =>
  if y<atSite q 6 then bit (77+y) else (30:Nat).testBit (y-atSite q 6).toNat

def board (q : Nat) (w : Word) := load (base q) q (w[0]?.getD false) (w[1]?.getD true)

def code (q : Nat) : Encoding where
  left.bits := List.ofFn fun i : Fin 143 => bit (79-↑i.val)
  left.positive := by rw [List.length_ofFn];decide
  right.bits := [false]
  right.positive := by decide
  start _ := atSite q 3
  data w := List.ofFn fun i : Fin 12 => board q w (atSite q 3+↑i.val)

theorem fixed (q : Nat) : Ready (base q) q := by
  constructor
  · intro i l
    rw [field,slide,base,if_pos (by unfold atSite;omega)]
    exact same (by omega)
  have w : Packet.Has (base q) (6+286*↑q) 9 30 := by
    intro i _
    rw [base,if_neg (by unfold atSite;omega),show (6+286*(q:Int)+↑i-atSite q 6).toNat=i by
      unfold atSite;omega]
  rw [field,slideWord,Cut.packedWord w]
  decide +kernel

theorem encoded (q : Nat) (w : Word) : (code q).row w=board q w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [board,load,put,if_neg (by unfold atSite at *;omega),put,
      if_neg (by unfold atSite at *;omega),base,if_pos (by unfold atSite at *;omega)]
    exact same (by unfold atSite at *;omega)
  split
  · rename_i h
    rw [List.length_ofFn] at h
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show atSite q 3+↑(i-atSite q 3).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  simp only [Period.read,List.length_cons,List.length_nil,Nat.zero_add,List.get_eq_getElem,Nat.mod_one,
    List.getElem_cons_zero]
  rw [board,load,put,if_neg (by unfold atSite at *;omega),put,
    if_neg (by unfold atSite at *;omega),base,if_neg (by unfold atSite at *;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 30<2^9)
    (Nat.pow_le_pow_right (by decide) (by unfold atSite at *;omega : 9≤(i-atSite q 6).toNat)))).symm

theorem installed (q : Nat) (a b : Bool) : (code q).row [a,b]=load (base q) q a b := by
  rw [encoded];rfl

theorem independent (x : Row) (q : Nat) (a b : Bool) :
    load x q (!a) b=Copy.flip (load x q a b) (atSite q 8) ∧
    load x q a (!b)=Copy.flip (load x q a b) (atSite q 3) := by
  have e : atSite q 3≠atSite q 8 := by unfold atSite;omega
  constructor <;> funext y <;> by_cases u : y=atSite q 3 <;> by_cases v : y=atSite q 8
  all_goals simp_all [load,put,Copy.flip,Ne.symm e]

theorem literal (q : Nat) (a b : Bool) :
    let x := (code q).row [a,b]
    x (atSite q 3)=b ∧ x (atSite q 8)=(!a) ∧
    (code q).row [!a,b]=Copy.flip x (atSite q 8) ∧
    (code q).row [a,!b]=Copy.flip x (atSite q 3) := by
  dsimp only
  rw [installed,installed,installed]
  refine ⟨?_,?_,independent ..⟩
  · rw [load,put,if_neg (by unfold atSite;omega),put,if_pos rfl]
  rw [load,put,if_pos rfl]

theorem autonomous (q : Nat) (a b : Bool) :
    (∃ t,double (trace ((code q).row [a,b]) 2) t) ↔ Halts CTS.next CTS.halted (Duet.start a b) := by
  rw [installed,intrinsic (fixed q)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
