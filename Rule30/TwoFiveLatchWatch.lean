import Rule30.TwoFiveLatchMarker
import Rule30.TwoFiveLatchStream

/-! Exact all-tick characterization for any increasing stream of tests. -/
namespace Rule30.Two.Feedback.Five.Latch.Series
open Marker Recurrent
variable (f : Series)

private theorem valid {a : Test} {s : State} :
    (packet (a.action s)).testBit 2=true ↔ a.action s=0 := by
  rcases a with ⟨b,c⟩
  decide +revert +kernel

theorem state (u : List Test) : signal u=true ↔ (tape u).action 4=0 := by
  rw [signal,← List.reverse_reverse u]
  cases u.reverse with
  | nil => decide
  | cons a v =>
    rw [List.reverse_cons,compose]
    exact valid (a:=a) (s:=(tape v.reverse).action 4)

theorem gate {n : Nat} {u v : List Test} {a : Test} (e : f.word n=u++a::v)
    {j : Nat} (l : j<26) :
    seen f.initial (26*u.length+j) ↔
      j=0 ∧ f.observed u.length=true ∧ a=⟨true,false⟩ := by
  let t := 26*u.length+j
  let m := n+u.length+2
  obtain ⟨w,h⟩ := f.later (m:=n) (n:=m) (by unfold m;omega)
  rw [e,List.append_assoc,List.cons_append] at h
  have q : seen f.initial t ↔ seen (setup (f.word m)) t := by
    have g := f.grows m
    have r (i : Nat) :
        run f.initial t (Marker.site t+i)=run (setup (f.word m)) t (Marker.site t+i) :=
      light_cone (fun z lo _ => f.segment m z (by unfold Marker.site t m at *;omega))
    simp only [seen,Packet.Has,r]
  have d := execute (u:=u) (v:=a::(v++w)) (Device.start (tape (u++a::(v++w))) 0 4)
  rw [q,h,show t=13*(2*u.length)+j by unfold t;omega,Marker.advance,
    f.sample e,state]
  exact Marker.exact (a:=a) d.split.1 l

theorem watch (t : Nat) :
    seen f.initial t ↔
      t%26=0 ∧ f.observed (t/26)=true ∧ f.input (t/26)=⟨true,false⟩ := by
  let k := t/26
  have h := f.grows k
  obtain ⟨u,a,v,e,l⟩ : ∃ u a v, f.word k=u++a::v ∧ u.length=k := by
    refine ⟨(f.word k).take k,(f.word k)[k],(f.word k).drop (k+1),?_,
      by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]⟩
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have r : f.input k=a := by
    rw [input,e,List.getElem?_append_right (by omega),← l,Nat.sub_self];rfl
  have z := f.gate e (j:=t%26) (by omega)
  rw [l,show 26*k+t%26=t by unfold k;omega,← r] at z
  exact z

end Rule30.Two.Feedback.Five.Latch.Series
