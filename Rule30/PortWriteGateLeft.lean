import Rule30.PortWriteGateRule

/-!
Certify the exact program returned by the replay compiler. The
prefix and the period are both indexed from the gate outwards.
-/
namespace Rule30.PortWrite.Gate
open Diagonal.Packets
open Carrier

def code (n : Nat) :=
  if n<122 then (0x41e20f2c7d80e18b44aed73259ba55 : Nat).testBit n
  else (0x20f : Nat).testBit ((n-122)%13)

def referenceRow : Row := fun j => if j≤0 then code (-j).toNat else false

theorem periodic (n : Nat) (h : 122≤n) : code (n+13)=code n := by
  rw [code,code,if_neg (by omega),if_neg (by omega),
    show (n+13-122)%13=(n-122)%13 by omega]

private theorem edge (i : Fin 16) :
    mask.testBit (15-i.val) = code i.val := by decide +revert +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem table (i : Fin 147) :
    sample referenceRow 14 ((12:Int)-i.val)=code i.val := by
  decide +revert +kernel

theorem shift (n : Nat) :
    Ground.right referenceRow 14 (-↑(n+16:Nat))=code n := by
  have ok (k : Nat) (lt : k<147) :
      Ground.right referenceRow 14 (-↑(k+16:Nat))=code k := by
    have h := table ⟨k,lt⟩
    dsimp only at h
    rw [sample_eq,ray,show (12:Int)-↑k-↑(14:Nat) =
        -↑(k+16:Nat)+↑(14:Nat) by omega] at h
    exact h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n<147
    · exact ok n a
    rw [←show code (n-13)=code n from
      (periodic (n-13) (by omega)).symm.trans (by rw [Nat.sub_add_cancel (by omega)]),
      ← ih (n-13) (by omega)]
    apply Spatial.cone
    intro l hl
    rw [referenceRow,referenceRow,if_pos (by omega),if_pos (by omega)]
    have e := periodic (-(-↑(n-13+16:Nat)+(l:Int))).toNat (by omega)
    rwa [show (-(-↑(n-13+16:Nat)+(l:Int))).toNat+13=
       (-(-↑(n+16:Nat)+(l:Int))).toNat by omega] at e


theorem actual (j : Nat) : tape program 0 (-↑j)=code j := by
  let v : Bits := fun _ => false
  have lo (n : Nat) : row v (-↑n)=tape program 0 (-↑n) := by
    rw [row,start,load,if_pos (by omega)]
  have low (n : Nat) : referenceRow (-↑n)=code n := by
    rw [referenceRow,if_pos (by omega),Int.neg_neg,Int.toNat_ofNat]
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases lt : j<16
    · have a := raw (15-j) (by omega)
      rw [show (↑(15-j:Nat):Int)-15= -↑j by omega] at a
      exact a.trans (edge ⟨j,lt⟩)
    rw [←lo,←low]
    let n := j-16
    have out : Ground.right (row v) 14 (-↑j) = Ground.right referenceRow 14 (-↑j) := by
      have a := (stage v 1).1 (-↑n) (by omega)
      rw [station,move,Nat.mul_one,Nat.mul_one,ih n (by unfold n;omega),
        show -(↑n:Int)-↑(2:Nat)= -↑j+↑(14:Nat) by unfold n;omega] at a
      have b := shift n
      rw [show n+16=j by unfold n;omega] at b
      exact a.trans b.symm
    refine Spatial.cancel ?_ out
    intro u pos _
    by_cases nonpos : -↑j+(u:Int)≤0
    · rw [show -↑j+(u:Int)= -↑(j-u:Nat) by omega,lo,low,ih _ (by omega)]
    rw [row,start,load,referenceRow,if_neg nonpos,if_neg nonpos]

def assembly : Encoding := box program 122 13 (by decide)

theorem compiled (data : List Bool) :
    assembly.row data = row (blankPad data) := by
  apply boxed
  intro j hj
  rw [actual,actual,periodic j hj]

theorem loadedGate (r s t : Bool) (w : List Bool) :
    assembly.row (header r s t ++ w)=row (input r s t (blankPad w)) := by
  rw [compiled,encoded]

end Rule30.PortWrite.Gate
