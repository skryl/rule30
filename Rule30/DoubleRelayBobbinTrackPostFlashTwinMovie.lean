import Rule30.DoubleRelayBobbinTrackPostFlashTwinDock

/-! A single open path, repeated raw payload copies, and the actual
movie under an intervention. The two branches share every arrival
date. The finite walker starts on any observed Flash high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Open witness splice carries)
set_option Elab.async false

abbrev Film := Nat → Row

def path (p : Film) (t u : Nat) := p (t+u) (Age.head u)

def changed (x : Row) (d : Nat) (i : Int) : Film :=
  fun u => if u<d then run x u else run (Quiet.Beam.veto x d i) (u-d)

def delay (t : Nat) := t+date (alignment t)

/-- The register receives neither L nor the current date. After wake,
it uses only the three samples per stop and its one-bit parity. -/
structure Record (p : Film) (L : Nat) (b : Bool) : Prop where
  flash : alarm (p (L+1))=true ∧ ∀u<L+1,alarm (p u)=false
  cofinal : ∀cut,∃u,cut≤u ∧ alarm (p u)=true
  first : ∀m,
    (p (L+26*m) (Age.place m)=false ∧ p (L+26*m+1) (Age.place m)=false) ∧
    ∀j<L+26*m,¬(p j (Age.place m)=false ∧ p (j+1) (Age.place m)=false)
  data : ∀m,p (L+26*m+10) (Age.place m)=xor b (parity m)
  settle : ∀u,alarm (p u)=true → ∀r j,u-L<j → (read (path p u) false r j).2=b

variable {x y : Row} {i j : Int} {t d k : Nat} {p : Film} {b : Bool}

private theorem recordBy (h : Ready (run x t) (site (alignment t)))
    (c : run x t (mouth t)=b) (same : ∀u j,j≤2 → p u j=run x u j) :
    Record p (delay t) b := by
  obtain ⟨a,f⟩ := triggered h
  have e : begins x (delay t+1) := start a f
  have test (u : Nat) : alarm (p u)=alarm (run x u) := by
    rw [alarm,alarm,same _ _ (by decide),same _ _ (by decide),same _ _ (by decide),
        same _ _ (by decide)]
  have obs (m : Nat) : Age.place m≤2 := by unfold Age.place; omega
  have v : Age.Wave x (delay t) := Age.wave a f
  refine ⟨⟨(test _).trans e.1,fun u l => (test _).trans (e.2 _ l)⟩,?_,?_,?_,?_⟩
  · intro cut
    obtain ⟨u,l,g⟩ := (recurring a cut).mpr f.rings
    exact ⟨u,l,(test _).trans g⟩
  · intro m
    simp only [same _ _ (obs m)]
    exact v m
  · intro m
    have z := h.payload m
    rw [parity_add,(fit t).2.2,Bool.false_xor,←run_add,←Nat.add_assoc,←Nat.add_assoc] at z
    rw [same _ _ (obs _),←c]
    exact z
  intro u g r s l
  have w : Age.awake x u := (test u).symm.trans g
  have q : delay t+1≤u :=
    Nat.le_of_not_gt fun l => Bool.false_ne_true ((e.2 _ l).symm.trans w)
  unfold delay at q l
  have z : path p u=Age.path (run x t) (u-t) := by
    funext v
    rw [path,same _ _ (by unfold Age.head Age.place; omega),Age.path,←run_add,
      show t+(u-t+v)=u+v by omega]
  rw [z,←(fit t).2.2]
  exact (h.stable (t:=u-t) (j:=s) (by omega) r (by omega)).trans c

theorem record (h : Ready (run x t) (site (alignment t))) :
    Record (run x) (delay t) (run x t (mouth t)) :=
  recordBy h rfl (fun _ _ _ => rfl)

theorem original (x : Row) (t : Nat) (i : Int) :
    Record (run (connect x t i)) (delay t) (run x t i) := by
  have g := record (held x t i)
  rwa [incoming] at g

private theorem earlier (h : Ready (run x (d+k)) (site (alignment (d+k))))
    (v : i-↑k=mouth (d+k)) :
    Ready (run (witness x d i) (d+k)) (site (alignment (d+k))) := by
  constructor
  · intro j l
    rw [Pin.Passage.west (by unfold mouth at v;omega)]
    exact h.1 _ l
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases q : z<12
  · rw [Center.word_bit _ _ q,Center.word_bit _ _ q,Pin.Passage.west (by unfold mouth at v; omega)]
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt q)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g)]

theorem reversed (h : Ready (run x (d+k)) (site (alignment (d+k))))
    (v : i-↑k=mouth (d+k)) (o : Open x d i k) :
    Record (changed x d i) (delay (d+k)) (!run x (d+k) (mouth (d+k))) := by
  have r := earlier h v
  apply recordBy r
  · rw [←v]
    exact carries o (Nat.le_refl _)
  intro u j l
  rw [changed]
  split
  next e =>
    rw [history h (show u≤d+k by omega) _ (by omega),
        history r (show u≤d+k by omega) _ (by omega)]
  next e => rw [←splice,←run_add,Nat.add_sub_of_le (by omega)]

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
