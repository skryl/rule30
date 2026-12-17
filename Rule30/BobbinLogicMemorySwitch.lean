import Rule30.BobbinLogicMemoryHold

/-! One optional high in a binary slot. Its position depends on
the number of holding sweeps but is common to both target words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def select (b : Bool) (u : Word) := if b then false::u else u

def edit (t : Nat) (b : Bool) : Word :=
  if t%2=0 then [false,false,b,false,false] else [false,b,false,false,false]

def tape (r : Tape) (t : Nat) (b : Bool) (u : Word) :=
  Energy.literal 0 r ++ edit t b ++ Energy.literal 0 (data t u) ++ children marker

theorem edit.scanAt (t : Nat) (b : Bool) :
    scan 0 (edit t b)=⟨0,if b then [digit t false] else []⟩ := by
  unfold edit digit
  split <;> cases b <;> rfl

theorem install (r : Tape) (t : Nat) (b : Bool) (u : Word) :
    scan 0 (tape r t b u)=state r t (select b u) := by
  rw [tape,List.append_assoc,List.append_assoc,
    scan.append,Energy.install]
  change pre r (scan 0 (edit t b++(Energy.literal 0 (data t u)++children marker)))=_
  rw [scan.append,edit.scanAt]
  change pre r (pre (if b then [digit t false] else [])
    (scan 0 (Energy.literal 0 (data t u)++children marker)))=_
  rw [scan.append,Energy.install]
  change pre r (pre (if b then [digit t false] else []) (pre (data t u) (send 0 marker)))=_
  rw [show send 0 marker=⟨1,marker⟩ by decide]
  cases b <;> simp [state,pre,data,select,List.append_assoc]

theorem size (r : Tape) (t : Nat) (b : Bool) (u : Word) :
    (tape r t b u).length=5*(r.length+u.length)+11 := by
  have l : (edit t b).length=5 := by unfold edit; split <;> rfl
  simp only [tape,List.length_append,Energy.size,data,List.length_map,l]
  change 5*r.length+0+5+(5*u.length+0)+6=_
  omega

theorem oneBit (r : Tape) (t : Nat) (u : Word) :
    ∃a c : Word,a.length=5*r.length+(if t%2=0 then 2 else 1) ∧
    ∀b,tape r t b u=a++b::c := by
  let a : Word := if t%2=0 then [false,false] else [false]
  let c : Word := if t%2=0 then [false,false] else [false,false,false]
  refine ⟨Energy.literal 0 r++a,c++Energy.literal 0 (data t u)++children marker,?_,?_⟩
  · rw [List.length_append,Energy.size]
    unfold a
    split <;> rfl
  intro b
  have e : edit t b=a++b::c := by unfold a c edit;split <;> rfl
  simp only [tape,e,List.append_assoc,List.cons_append]

theorem low {r v : Tape} {t : Nat} (h : Armed r t 2 v) (b : Bool) (u : Word) :
    FirstLow (tape r t b u) t :=
  signal _ _ h (install r t b u) (tap.initial _)

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
