import Rule30.TwoFiveLatchRun

/-!
Infinite operation with a fixed space-time readout. For any growing
family of test prefixes, 38 input cells per test suffice simultaneously
for the whole future. The success signal can be read every 26 ticks at
offset 2 of the moving packet, without knowing the clause boundaries.
The left input may have no periodic tail.
-/
namespace Rule30.Two.Feedback.Five.Latch
open Control Routing.Op Recurrent

structure Series where
  word : Nat → List Test
  grows : ∀ n, n<(word n).length
  later : ∀ {m n}, m≤n → ∃ w, word n=word m++w

namespace Series
variable (f : Series)

def need (i : Int) := ((-i).toNat-1)/38

def setup (w : List Test) := (tape w).seed 0 4

def initial : Row := fun i => setup (f.word (need i)) i

def input (k : Nat) := (f.word k)[k]?.getD ⟨false,false⟩
def observed (k : Nat) := run f.initial (26*k) (2-12*k)
def signal (w : List Test) := (packet ((tape w).action 4)).testBit 2

theorem append (u v : List Test) : (tape (u++v)).tape=(tape u).tape++(tape v).tape := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,tape,tape]
    change a.codes++(tape (u++v)).tape=(a.codes++(tape u).tape)++(tape v).tape
    rw [ih,List.append_assoc]

theorem share (u v : List Test) (i : Int) (l : -38*↑u.length≤i) :
    setup (u++v) i=setup u i := by
  by_cases g : i<0
  · rw [setup,setup,Device.seed,Device.seed,if_pos g,if_pos g,Device.strip,Device.strip,
      append,Device.tape_append]
    apply Dense.pins (tape u).safe (n:=0)
    · intro j lo hi;omega
    · change -(↑(19*(tape u).cost+0:Nat):Int)≤i
      rw [cost];omega
    exact g
  simp only [setup,Device.seed,if_neg g]

theorem segment (n : Nat) (i : Int) (l : -38*↑(f.word n).length≤i) :
    f.initial i=setup (f.word n) i := by
  have g := f.grows (need i)
  have u : -38*↑(f.word (need i)).length≤i := by unfold need at *;omega
  unfold initial
  rcases Nat.le_total n (need i) with h|h
  · obtain ⟨w,e⟩ := f.later h
    rw [e,share _ _ _ l]
  obtain ⟨w,e⟩ := f.later h
  rw [e,share _ _ _ u]

theorem orbit {n : Nat} {u v : List Test} (_e : f.word n=u++v) (j : Int)
    (l : -38*↑(f.word n).length≤j-26*↑u.length) :
    run f.initial (26*u.length) j=run (setup (f.word n)) (26*u.length) j :=
  light_cone (fun i lo _ => f.segment _ _ (by omega))

theorem sample {n : Nat} {u v : List Test} (e : f.word n=u++v) :
    f.observed u.length=signal u := by
  have h := execute (u:=u) (v:=v) (Device.start (tape (u++v)) 0 4)
  have r := h.data 2 (by decide)
  rw [frame] at r
  rw [observed,f.orbit e _ (by rw [e,List.length_append];omega),e,signal,r,setup]
  congr 1 <;> omega

theorem last (n : Nat) : f.observed (f.word n).length=signal (f.word n) :=
  f.sample (List.append_nil _).symm

theorem command (k : Nat) :
    let z := run f.initial (26*k)
    z (-12*k-1)=(f.input k).bit := by
  obtain ⟨u,a,v,e,l⟩ : ∃ u a v, f.word k=u++a::v ∧ u.length=k := by
    have h := f.grows k
    refine ⟨(f.word k).take k,(f.word k)[k],(f.word k).drop (k+1),?_,by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]⟩
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have b := (reverse (execute (u:=u) (v:=a::v) (Device.start (tape (u++a::v)) 0 4))).1
  rw [frame,l] at b
  have r : f.input k=a := by
    rw [input,e,List.getElem?_append_right (by omega),← l,Nat.sub_self];rfl
  have p := f.orbit e (-12*k-1) (by rw [e,List.length_append,List.length_cons];omega)
  rw [l,e] at p
  dsimp only
  rw [r,p,← b,setup]
  congr 1 <;> omega

private theorem stays (s : State) (a : Test) (h : (packet s).testBit 2=true) :
    (packet (a.action s)).testBit 2=true := by
  rcases a with ⟨u,v⟩
  decide +revert +kernel

theorem holds (u v : List Test) (h : signal u=true) : signal (u++v)=true := by
  induction v generalizing u with
  | nil => simpa using h
  | cons a v ih =>
    rw [show u++a::v=(u++[a])++v by simp]
    apply ih
    rw [signal,compose]
    exact stays _ _ h

theorem sticky {i j : Nat} (l : i≤j) (a : f.observed i=true) : f.observed j=true := by
  have b := f.grows j
  let u := (f.word j).take i
  let v := ((f.word j).drop i).take (j-i)
  let w := ((f.word j).drop i).drop (j-i)
  have h : f.word j=(u++v)++w := by
    rw [List.append_assoc];unfold u v w;rw [List.take_append_drop,List.take_append_drop]
  have p : u.length=i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have q : (u++v).length=j := by simp only [List.length_append,p,v,List.length_take,List.length_drop];omega
  have x := f.sample (n:=j) (u:=u) (v:=v++w) (by rw [← List.append_assoc];exact h)
  have y := f.sample h
  rw [p,a] at x
  rw [q] at y
  exact y.trans (holds u v x.symm)

end Series
end Rule30.Two.Feedback.Five.Latch
