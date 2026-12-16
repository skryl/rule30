import Rule30.TrackQuorumFixed

/-! First differences on a stationary column. The test may depend
on the absolute time, the whole earlier record of this column,
and every cell farther east through the current instant. Only the
distinguished bit at the current time is withheld. -/
namespace Rule30.TrackQuorum
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def atTime (p : CTS.Program) (s : Int) (n d : Nat) := (s-ray p n d).toNat

def archive (s : Int) (x : Row) (t : Nat) : View := fun u i =>
  if u<t then run x u (s+i) else run x t (s+1+i)

abbrev Test := Nat → Bool → View → Prop
def separates (F : Test) := ∀t v,F t false v ∨ F t true v
def test (s : Int) (F : Test) : Alarm := fun x t => F t (run x t s) (archive s x t)

def sparse (p : CTS.Program) (s : Int) (h : Nat) (F : Test) : Alarm := fun x t =>
  ∃n,h≤n ∧ ∃d,1≤d ∧ d≤2 ∧ t=atTime p s n d ∧ test s F x t

variable {p : CTS.Program} {s : Int} {cut h : Nat} {F : Test}

theorem archive_agree {x y : Row} {j : Int} {t : Nat} (r : Rightmost x y j)
    (e : s=j+t) : archive s x t=archive s y t := by
  funext u i
  rw [archive,archive]
  split
  · apply light_cone
    intro k l _
    exact r.2 _ (by omega)
  apply light_cone
  intro k l _
  exact r.2 _ (by omega)

theorem fork {x y : Row} {j : Int} {t : Nat} (r : Rightmost x y j) (e : s=j+t)
    (ok : separates F) : test s F x t ∨ test s F y t := by
  have a := (Ruler.front r t).1
  rw [Ruler.frame,Ruler.frame,←e] at a
  rw [test,test,archive_agree r e]
  have b := ok t (archive s y t)
  cases u : run x t s <;> cases v : run y t s <;> rw [u,v] at a
  · contradiction
  · exact b
  · exact Or.symm b
  contradiction

theorem sparse_covers (p : CTS.Program) (l : (cut:Int)≤s+4+24*(h:Int))
    (ok : separates F) : Covers p (sparse p s h F) cut h := by
  intro n a d c f x y r
  have b := bound p (24*n+d)
  have v : cut≤atTime p s n d ∧ s=ray p n d+↑(atTime p s n d) := by
    unfold atTime ray
    omega
  rcases fork r v.2 ok with e | e
  · exact Or.inl ⟨_,v.1,n,a,d,c,f,rfl,e⟩
  exact Or.inr ⟨_,v.1,n,a,d,c,f,rfl,e⟩

theorem station_covers (p : CTS.Program) (l : (cut:Int)≤s+4+24*(h:Int))
    (ok : separates F) : Covers p (test s F) cut h := by
  have z (x : Row) : Heard (sparse p s h F) cut x → Heard (test s F) cut x := by
    rintro ⟨t,a,_,_,_,_,_,_,b⟩
    exact ⟨t,a,b⟩
  intro n a d b c x y r
  exact (sparse_covers p l ok n a d b c x y r).imp (z x) (z y)

theorem unique (p : CTS.Program) (l : (cut:Int)≤s+4) (ok : separates F)
    (u v : Word) (a : ¬Heard (test s F) cut (seed p u))
    (b : ¬Heard (test s F) cut (seed p v)) : u=v :=
  (station_covers p (h:=0) (by omega) ok).unique [] (by decide) a b

theorem capacity (p : CTS.Program) (l : (cut:Int)≤s+4+24*(h:Int)) (ok : separates F) :
    ∃pool : List Word,pool.length≤2^h ∧
      ∀w : Word,h≤w.length → ¬Heard (test s F) cut (seed p w) → w∈pool :=
  (station_covers p l ok).capacity

theorem stationary (s : Int) (cut : Nat) (ok : separates F) :
    ∃N : Nat,∀n,N≤n → ¬DoubleRelay.Bobbin.Track.Fixed.report (infinite n) ∧
      Heard (test s F) cut (infinite n) :=
  (station_covers _ (s:=s) (cut:=cut) (h:=(↑cut-s).toNat) (by omega) ok).falseAlarms

/-- Even restricting the alarm to two fixed, input-independent
dates per letter cannot save a test in this class. -/
theorem sparseFalse (l : (cut:Int)≤s+4+24*(h:Int)) (ok : separates F) :
    ∃N : Nat,∀n,N≤n → ¬DoubleRelay.Bobbin.Track.Fixed.report (infinite n) ∧
      Heard (sparse DoubleRelay.Bobbin.Track.Fixed.source s h F) cut (infinite n) :=
  (sparse_covers _ l ok).falseAlarms

theorem predictor (s : Int) (cut : Nat) (g : Guess) :
    ∃N : Nat,∀n,N≤n → ∃t,cut≤t ∧
      run (infinite n) t s≠g t (archive s (infinite n) t) := by
  obtain ⟨N,f⟩ := stationary (F:=fun t b a => b≠g t a) s cut
    (fun t a => by cases g t a <;> simp)
  exact ⟨N,fun n l => (f n l).2⟩

end Rule30.TrackQuorum
