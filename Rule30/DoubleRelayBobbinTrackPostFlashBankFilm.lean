import Rule30.DoubleRelayBobbinTrackPostFlashBankRank

/-! Normal evolution except at the designated child cells. The proof
uses complete alternate rows for comparison. The initial row never
depends on a replacement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def passed (t : Nat) := (t+62)/65
def splice (u v : Bits) (k : Nat) := v.take k ++ u.drop k
def trial (u v : Bits) (t : Nat) := run (row (splice u v (passed t))) t

variable {u v : Bits} {i t : Nat}

theorem origin (u v : Bits) : trial u v 0=row u := by
  simp [trial,show passed 0=0 by decide,splice,run]

theorem natural (u : Bits) (t : Nat) : trial u u t=run (row u) t := by
  simp [trial,splice]

theorem length (s : u.length=v.length) (k : Nat) : (splice u v k).length=v.length := by
  rw [splice,List.length_append,List.length_take,List.length_drop];omega

theorem full (s : u.length=v.length) (l : v.length≤passed t) :
    trial u v t=run (row v) t := by
  simp [trial,splice,List.take_of_length_le l,List.drop_eq_nil_of_le (by omega : u.length≤passed t)]

theorem continuity (s : u.length=v.length)
    (away : ∀i<v.length,t+1≠dateAt i) :
    trial u v (t+1)=Rule30.step (trial u v t) := by
  by_cases h : v.length≤passed t
  · rw [full s (show v.length≤passed (t+1) by unfold passed at *;omega),full s h]
    rfl
  have e := away (passed t) (by omega)
  rw [trial,trial,show passed (t+1)=passed t by unfold passed dateAt at *;omega]
  rfl

/-- The only nonstandard step is this three-site overwrite. -/
theorem replace (s : u.length=v.length) (h : i<v.length) :
    trial u v (dateAt i)=
      overwrite (Rule30.step (trial u v (65*i+2))) (pin v.length i) v[i] := by
  rw [trial,trial,show passed (dateAt i)=i+1 by unfold passed dateAt;omega,
    show passed (65*i+2)=i by unfold passed;omega]
  have l : i<u.length := by omega
  have g := reset (v.take i) (u.drop (i+1)) u[i] v[i]
  dsimp only at g
  rw [List.length_take,Nat.min_eq_left (by omega),List.length_drop,
    show i+(u.length-(i+1))+1=v.length by omega] at g
  rw [splice,splice,List.take_succ_eq_append_getElem h,List.append_assoc,List.singleton_append,
    List.drop_eq_getElem_cons l]
  exact g.symm

theorem column (s : u.length=v.length) (t : Nat) :
    trial u v t 2=run (row v) t 2 := by
  by_cases l : v.length≤passed t
  · rw [full s l]
  have z : t≤date v.length := by unfold date passed at *;omega
  have p := (fits _).exterior (aperture (splice u v (passed t))).1
    (show t≤date (splice u v (passed t)).length by rw [length s];exact z) 2 (by decide)
  exact p.trans ((fits _).exterior (aperture v).1 z 2 (by decide)).symm

/-- Read the original heads just before replacing their child. -/
theorem parents (s : u.length=v.length) (l : i<u.length) :
    let j := pin v.length i
    trial u v (65*i+1) (j-1)=(!u[i]) ∧ trial u v (65*i+2) (j-1)=u[i] := by
  let z := splice u v i
  have e : z.length=v.length := length s _
  have g := seen z (i:=i) (by omega)
  have b : z[i]'(by omega)=u[i] := by
    unfold z splice
    rw [List.getElem_append_right (by rw [List.length_take];omega),
        List.getElem_drop]
    have m := List.length_take (l:=v) (i:=i)
    congr 1
    omega
  rw [Seen,b,e] at g
  rw [trial,trial,show passed (65*i+1)=i by unfold passed;omega,
    show passed (65*i+2)=i by unfold passed;omega]
  exact ⟨g.1,g.2.1⟩

theorem children (s : u.length=v.length) (h : i<v.length) :
    let j := pin v.length i
    let a := v[i]
    let r := a || (v.take i).contains true
    trial u v (65*i+3) (j-2)=(!a) ∧ trial u v (65*i+3) (j-1)=a ∧
    trial u v (65*i+3) j=false ∧ trial u v (65*i+3) (j+2)=a ∧
    trial u v (65*i+13) (j-4)=r ∧ trial u v (65*i+65) (j-20)=r := by
  let z := splice u v (i+1)
  have e : z.length=v.length := length s _
  have b : z[i]'(by omega)=v[i] := by
    unfold z splice
    rw [List.getElem_append_left (by rw [List.length_take];omega),List.getElem_take]
  have p : z.take i=v.take i := by
    unfold z splice
    rw [List.take_append_of_le_length (by rw [List.length_take];omega),
        List.take_take,Nat.min_eq_left (by omega)]
  have g := (seen z (i:=i) (by omega)).2.2
  rw [b,e,p] at g
  simp only [trial,show passed (65*i+3)=i+1 by unfold passed;omega,
    show passed (65*i+13)=i+1 by unfold passed;omega,
    show passed (65*i+65)=i+1 by unfold passed;omega]
  exact g

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
