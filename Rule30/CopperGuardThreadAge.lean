import Rule30.CopperGuardThreadLive

/-!
Age arithmetic for the raw input. The only difference within a
pair contributes exactly 2^line. The extra slot identifier and
padding lie strictly above it.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Queue.Binary (appended)

def line (j : Nat) := 4*choice j+1
def extra (s j : Nat) := Siren.encode (zeros (4*(s-j)))
def base (s : Nat) := age 0 (Siren.encode (virtual s))
def delta (s j : Nat) (b : Bool) := age 0 (input s j b)-base s
def order (j : Nat) (b : Bool) := line j+4*b.toNat

theorem joinCode (u v : Word) : Siren.encode (u++v)=Siren.encode u++Siren.encode v := by
  rw [Siren.encode,plainJoin,Siren.join];rfl

theorem appendAge (u v : Word) :
    age 0 (u++v)=age 0 u+2^(u.length+1)*body v := by
  rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,appended,Nat.pow_succ,
    Nat.mul_assoc,Nat.mul_left_comm (2^u.length)]
  omega

theorem higher (u v : Word) :
    age 0 (u++true::v)=age 0 (u++false::v)+2^(u.length+1) := by
  rw [appendAge,appendAge,body,body,Bool.toNat_true,Bool.toNat_false,
    show 1+1+2*body v=(1+0+2*body v)+1 by omega,Nat.mul_succ];omega

theorem changed (s j : Nat) :
    age 0 (input s j false)=age 0 (input s j true)+2^line j := by
  obtain ⟨u,v,e,f⟩ := oneEncoded s j
  rw [f,f,line,←e]
  exact higher u v

theorem virtualSize (s : Nat) : (Siren.encode (virtual s)).length=4*(4*s+5) := by
  rw [Siren.size,virtual,List.length_append,copies,show I.length=4 from rfl,
    show [false].length=1 from rfl];omega

theorem extension (s j : Nat) (h : j≤s) :
    ∃ u v : Word, u.length=4*(choice j+1) ∧
      Siren.encode (virtual s)++extra s j = u++false::v ∧ input s j true=u++true::v := by
  let a := rep I j++[false,true,false]
  let z := rep I (s-j)++zeros (pad s j)
  have e : virtual s++zeros (4*(s-j))=a++false::z := by
    have t : rep I (s+1)=rep I j++I++rep I (s-j) := by
      rw [GuardBatch.snoc,join,show j+1+(s-j)=s+1 by omega]
    rw [virtual,t]
    simp only [a,z,List.append_assoc,I,List.cons_append,List.nil_append]
    rw [show zeros (pad s j)=false::zeros (4*(s-j)) from List.replicate_succ]
  have f : source s j true=a++true::z := by
    simp only [a,z,source,D,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  refine ⟨Siren.encode a,false::false::false::Siren.encode z,?_,?_,?_⟩
  · rw [Siren.size,show a.length=choice j+1 by
      unfold a choice
      rw [List.length_append,copies,show I.length=4 from rfl,
        show [false,true,false].length=3 from rfl];omega]
  · rw [extra,←joinCode,e,joinCode,Siren.first]
  rw [input,f,joinCode,Siren.first]

theorem identified (s j : Nat) (h : j≤s) :
    age 0 (input s j true)=base s+2^(line j+4)+
      2^(4*(4*s+5)+1)*body (extra s j) := by
  obtain ⟨u,v,f,a,b⟩ := extension s j h
  rw [b,higher,←a,appendAge,virtualSize,f,show 4*(choice j+1)+1=line j+4
    by unfold line;omega,base,Nat.add_right_comm]

theorem combine (p z : Nat) : p*2^4*z+p=p*(1+2*(8*z)) := by
  rw [Nat.mul_assoc,←Nat.mul_succ]
  exact congrArg (p*·) (by omega)

theorem ages (s j : Nat) (h : j≤s) (b : Bool) :
    base s+delta s j b=age 0 (input s j b) ∧
    ∃ z, delta s j b=2^order j b*(1+2*z) := by
  let u := body (extra s j)
  let a := 4*(4*s+5)+1-(line j+4+1)
  let v := 2^a*u
  have f : age 0 (input s j true)=base s+2^(line j+4)*(1+2*v) := by
    rw [identified s j h,show 4*(4*s+5)+1=line j+4+1+a by unfold a line choice;omega,
      Nat.pow_add _ _ a,Nat.pow_succ 2 (line j+4),Nat.mul_assoc,Nat.mul_assoc,
      Nat.add_assoc,Nat.mul_add _ 1,Nat.mul_one]
  have t : base s≤age 0 (input s j true) := by rw [f];exact Nat.le_add_right _ _
  cases b
  · have e := Nat.add_sub_of_le (show base s≤age 0 (input s j false) by
      rw [changed];exact Nat.le_trans t (Nat.le_add_right _ _))
    refine ⟨e,8*(1+2*v),?_⟩
    change delta s j false=2^(line j)*(1+2*(8*(1+2*v)))
    rw [delta,changed,f,Nat.add_assoc, Nat.add_sub_cancel_left,Nat.pow_add _ _ 4,
      combine]
  refine ⟨Nat.add_sub_of_le t,v,?_⟩
  rw [delta,f,Nat.add_sub_cancel_left]
  rfl

end Rule30.Copper.GuardThread
