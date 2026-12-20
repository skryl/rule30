import Rule30.BobbinLogicReturnSampleGrid

/-! Three whole words determine a two-register frame. The inserted
blocks may start at different positions in the two presentations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
open Action (rep)
set_option Elab.async false

variable {l r a b u v c d : Tape}

theorem move (f : l++u++(a++r)=l++a++v++r) :
    u++a=a++v := by
  apply List.append_cancel_left (as:=l)
  apply List.append_cancel_right (bs:=r)
  simpa only [List.append_assoc] using f

theorem insert (e : l++r=a++b) (f : l++u++r=a++v++b) (g : l++c=a++d) :
    l++u++c=a++v++d := by
  rcases List.append_eq_append_iff.mp e with ⟨x,h,k⟩|⟨x,h,k⟩
  · rw [h,k] at f
    have z := move f
    rw [h,List.append_assoc] at g
    rw [h,List.append_cancel_left g]
    simp only [List.append_assoc,←List.append_assoc u x,z]
  rw [h,k] at f
  have z := move f.symm
  rw [h,List.append_assoc] at g
  rw [h,←List.append_cancel_left g]
  simp only [List.append_assoc,←List.append_assoc v x,z]

theorem mix {l m r a b c x y u v : Tape}
    (e : l++m++r=a++b++c)
    (f : l++x++m++r=a++u++b++c)
    (g : l++m++y++r=a++b++v++c)
    (i j : Nat) :
    l++rep x i++m++rep y j++r=a++rep u i++b++rep v j++c := by
  have h := extend e g j
  rw [List.append_assoc l,List.append_assoc a] at e
  rw [List.append_assoc (l++x),List.append_assoc (a++u)] at f
  have k := extend e f i
  simp only [List.append_assoc] at h
  have q := insert e k h
  simpa only [List.append_assoc] using q

theorem corners {a b : Frame}
    (e : a.load 0 0=b.load 0 0) (f : a.load 1 0=b.load 1 0)
    (g : a.load 0 1=b.load 0 1) (x y : Nat) :
    a.load x y=b.load x y := by
  have n : Stack.count 1=1 := rfl
  simp only [Frame.load,State.mk.injEq,n,show Stack.count 0=0 by rfl,rep,List.append_nil] at e f g
  exact (State.mk.injEq ..).mpr ⟨e.1,mix e.2 f.2 g.2 _ _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
