import Rule30.CompassBellApertureSevenDuetRead

/-!
All Boolean functions of the two original literal inputs are available.
The induced operation on the generated pair is verified separately
under every single-cell or two-cell diagnostic.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet
open PairGate (Gate eval)

theorem standard (n : Nat) (a b : Bool) : Stable (flight n a b) :=
  fun i h => outside n a b i (by omega)

def initial (n : Nat) (g : Gate) (a b : Bool) :=
  paste (delayRail (reader g) 0 (time n)) (flight n a b)

theorem writes (n : Nat) (g : Gate) (a b : Bool) :
    let y := run (initial n g a b) (time n)
    y 15=first a b ∧ y 16=second a b ∧
    ∀ f e : Bool, Result (alter f e y) (value g a b f e) 49 := by
  have h := prelude (reader g) (d:=0) (standard n a b) (information n a b).1
  dsimp only [initial]
  rw [h.eq]
  obtain ⟨u,v⟩ := generated n a b
  refine ⟨u,v,?_⟩
  intro f e
  have r (s : Row) :
      alter f e (paste (reader g) s)=paste (reader g) (alter f e s) := by
    funext i
    by_cases l : i≤0
    · cases f <;> cases e <;> simp [alter,paste,flip,l,
        show i≠16 by omega,show i≠15 by omega]
    cases f <;> cases e <;> simp [alter,paste,flip,l]
  rw [r]
  exact choose (information n a b).2 g f e

theorem ordinary (n : Nat) (g : Gate) (a b : Bool) :
    Result (initial n g a b) (eval g (first a b) (second a b)) (time n+49) := by
  have h := prelude (reader g) (d:=0) (standard n a b) (information n a b).1
  have u := choose (information n a b).2 g false false
  simp only [alter,if_false,Bool.false_eq_true,value,Bool.xor_false,Result] at u
  rw [Result]
  split
  · rename_i e
    rw [if_pos e] at u
    exact h.completes u
  rename_i e
  rw [if_neg e] at u
  exact fun a => u (h.eventual.mp a)

theorem arbitrary (n : Nat) (g : Gate) (a b x y : Bool) :
    let s := run (initial n g a b) (time n)
    let z := alter (s 15 ^^ x) (s 16 ^^ y) s
    z 15=x ∧ z 16=y ∧ (∀ i,i≠15 → i≠16 → z i=s i) ∧
      Result z (eval g x y) 49 := by
  let s := run (initial n g a b) (time n)
  have same (u v : Bool) : (u ^^ (u ^^ v))=v := by cases u <;> cases v <;> rfl
  obtain ⟨u,v,z⟩ := changed s (s 15 ^^ x) (s 16 ^^ y)
  obtain ⟨l,r,d⟩ := writes n g a b
  have e := d (s 15 ^^ x) (s 16 ^^ y)
  rw [value,←l,←r,same,same] at e
  exact ⟨u.trans (same _ _),v.trans (same _ _),z,e⟩

theorem tail (n d : Nat) (g : Gate) : Tail (delayRail (reader g) d n) (n+50) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [show (pulses g).length=49 by simp [pulses]] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+50=n+50+1 by omega]
    exact (ih _).grow _

def size (n : Nat) := 6*(time n+50)
def install (n : Nat) (g : Gate) :=
  shell n (size n) (fun w => initial n g (inputs w).1 (inputs w).2)

theorem fixedElsewhere (n : Nat) (g : Gate) (a b : Bool) (i : Int)
    (p : i≠atA n) (q : i≠atB n) :
    initial n g a b i=initial n g false false i := by
  rw [initial,paste,fixed _ _ _ _ p q]
  rfl

theorem wired (n : Nat) (g : Gate) (w : List Bool) :
    (install n g).row w=initial n g (inputs w).1 (inputs w).2 := by
  apply shell_eq
  · intro i
    rw [initial,paste,if_pos (by omega),show (- -↑(i+size n:Nat):Int).toNat=i+size n by omega]
    exact tail (time n) 0 g i
  intro i l
  unfold literalB at l
  rw [initial,paste,if_neg (by omega),outside _ _ _ _ (by omega)]

theorem inputsAt (n : Nat) (g : Gate) (a b : Bool) :
    initial n g a b (atA n)=a ∧ initial n g a b (atB n)=b := by
  have l : ¬atA n≤0 := by unfold atA;omega
  have r : ¬atB n≤0 := by unfold atB;omega
  simpa only [initial,paste,l,r,if_false] using literal n a b

theorem final (n : Nat) (g : Gate) (a b : Bool) :
    Result ((install n g).row [a,b]) (eval g (first a b) (second a b)) (time n+49) := by
  rw [wired]
  exact ordinary n g a b

theorem every (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ n a b,
      Result ((install n g).row [a,b]) (p a b) (time n+49) ∧
      ∀ u v, eval g u v=p (recover u v).1 (recover u v).2 := by
  obtain ⟨g,h⟩ := PairGate.allMaps (fun u v => p (recover u v).1 (recover u v).2)
  refine ⟨g,?_⟩
  intro n a b
  refine ⟨?_,h⟩
  have t := final n g a b
  rw [h,inverse] at t
  exact t

end Rule30.Watched.Control.Seven.Edge.Duet
