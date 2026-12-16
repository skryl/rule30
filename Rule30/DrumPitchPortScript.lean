import Rule30.DrumPitchPortSlot

/-! Read the two real cells and any earlier eligible lamp in the
same slot. No intervention is needed when both cells are prepared
as part of the western program. -/
namespace Rule30.DrumPitch.Port
open DrumMirror.Rail (Held Tape copies)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x : Row} {ys : List Nat} {n k : Nat} {w u v b : Bool}

theorem wires (h : Held x (program n w u v++ys) 12 (source 0 b)) :
    advance x (period n) (-4)=u ∧ advance x (period n) (-1)=v := by
  have y := (openPort h).2
  have a : Tape (advance x (period n)) (head u v::(rest++(exitCode w++ys))) := y.tape
  have d := (a.next (protectedHead u v)).1
  have e : ∀ a b, (head a b).testBit 15=a ∧ (head a b).testBit 18=b := by decide +kernel
  exact ⟨(d 15 (by decide)).symm.trans (e u v).1,(d 18 (by decide)).symm.trans (e u v).2⟩

theorem given (h : Held x ys 12 (source 0 b)) : tap x=b ∧ packet x 0 := by
  have e : ∀ a, (source 0 a).testBit 3=a ∧ phase 0 a=0 := by decide +kernel
  refine ⟨(h.data 3 (by decide)).symm.trans (e b).1,?_⟩
  rw [← (e b).2]
  exact incoming h.data

theorem sample (h : Held x (program n w u v++ys) 12 (source 0 b)) (l : k≤n) :
    light (advance x (issueAt k))=b := by
  have a : ∃ zs, program n w u v++ys=(beginCode++copies wait k)++(cmd 4++zs) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [program,lead,DrumMirror.Rail.splitCopies]
    cases d with
    | zero =>
      rw [copies,List.append_nil]
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    | succ d =>
      rw [copies,wait]
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨zs,g⟩ := a
  rw [g] at h
  have z := (capture k b h).2
  rw [size,show 5*k+4=issueAt k by unfold issueAt;omega] at z
  exact emit z

theorem contact (h : Held x (program n w u v++ys) 12 (source 0 b)) (l : k≤n) :
    let z := advance x (period n)
    let y := advance x (period (n+1))
    tap y=xor (z (-4) && (light (advance x (issueAt k)) || !z (-1))) w ∧ packet y 0 := by
  dsimp only
  rw [(wires h).1,(wires h).2,sample h l]
  exact given (next h)

structure Op where
  data : Bool
  mask : Bool
  invert : Bool

def Op.code (o : Op) (n : Nat) := program n o.invert o.data o.mask
def Op.act (o : Op) (b : Bool) := result o.invert o.data o.mask b

def script (n : Nat) : List Op → List Nat
  | [] => []
  | o::os => o.code n++script n os

def eval : List Op → Bool → Bool
  | [],b => b
  | o::os,b => eval os (o.act b)

theorem semantics : ∀ u v b, (Op.mk u v false).act b=(if v then u && b else u) ∧
    (Op.mk u v true).act b=(!(if v then u && b else u)) := by decide +kernel

theorem concatenate (n : Nat) (p r : List Op) : script n (p++r)=script n p++script n r := by
  induction p with
  | nil => rfl
  | cons o p ih => rw [List.cons_append,script,script,ih,List.append_assoc]

theorem length (n : Nat) (p : List Op) : (script n p).length=3*period (n+1)*p.length := by
  induction p with
  | nil => rw [List.length_nil,Nat.mul_zero];rfl
  | cons o p ih =>
    have e : (o.code n).length=3*period (n+1) := by
      have t := total (n+1) o.invert
      rw [old] at t
      simp only [Op.code,program,List.length_append,gate,List.length_cons] at t ⊢
      exact t
    rw [script,List.length_append,e,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem runScript {p : List Op} (h : Held x (script n p++ys) 12 (source 0 b)) :
    Held (advance x (period (n+1)*p.length)) ys 12 (source 0 (eval p b)) := by
  induction p generalizing x b with
  | nil => rw [List.length_nil,Nat.mul_zero];exact h
  | cons o p ih =>
    rw [script,List.append_assoc,Op.code] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,add]
    exact ih (next h)

theorem atSlot {p r : List Op} (o : Op)
    (h : Held x (script n (p++o::r)++ys) 12 (source 0 b)) :
    Held (advance x (period (n+1)*p.length))
      (program n o.invert o.data o.mask++(script n r++ys)) 12 (source 0 (eval p b)) := by
  rw [concatenate,List.append_assoc,script,List.append_assoc] at h
  exact runScript h

end Rule30.DrumPitch.Port
