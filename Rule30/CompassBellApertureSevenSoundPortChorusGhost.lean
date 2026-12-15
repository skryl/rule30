import Rule30.CompassBellApertureSevenSoundPortChorusRoute

/-!
A shorter, fully parseable Queue launch makes an exact earlier
copy of every covered contact. It even has the same entire moving
half-row from the western edge of the contact onwards. The missing
final zero is incompatible with the phase of the real computation.
This argument is internal to a *single* orbit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus

def short : Word := [true,true,false,false,true,true,false,false,true,true]
def fake (i : Nat) := Queue.launch (address i) short

theorem spare (i : Nat) (v : Word) :
    Queue.launch (address i) (target++v)=fake i+2^(address i+32)*(1+2*Queue.body v) := by
  rw [Queue.added,fake,Queue.formula,Queue.formula,
    show Queue.limit (address i) target=address i+33 from rfl,Nat.pow_add,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add,←Nat.mul_add]
  congr 1
  change 2^33*Queue.body v+_=_+2^32*(1+2*Queue.body v)
  rw [show Queue.body target=Queue.body short+2^32 by decide]
  omega

variable {c : Clock} {i n k : Nat} {v : Word}

theorem copy (e : c.E+n=fake i)
    (f : c.E+k=Queue.launch (address i) (target++v)) :
    n<k ∧ ∀z≥pivot c i-29,c.row n z=c.row k z := by
  have g : k=n+2^(address i+32)*(1+2*Queue.body v) := by
    rw [spare,←e] at f
    omega
  have u := Nat.mul_pos (Nat.two_pow_pos (address i+32)) (show 0<1+2*Queue.body v by omega)
  refine ⟨by omega,?_⟩
  intro z l
  have t : c.tap (address i+32)≤pivot c i-↑(31:Nat) := level c (address i+1) 31
  rw [g,c.periodic _ _ _ _ (by omega)]

theorem ghost (h : Local c i) (e : c.E+n=fake i) :
    c.parse (c.row n) (address i) short=true ∧ Report (run c.x (c.P*n)) (spot c i n) := by
  have f : c.E+(n+2^(address i+32))=Queue.launch (address i) (target++[]) := by
    rw [spare,Queue.body,Nat.mul_zero,Nat.add_zero,Nat.mul_one,←Nat.add_assoc,e]
  have a := h.west _ [] ((c.parsed f ..).mpr ⟨rfl,rfl⟩)
  have b : West (c.row n) (pivot c i) := by
    intro j l
    rw [(copy e f).2 _ (by omega)]
    exact a j l
  exact ⟨(c.parsed e ..).mpr ⟨rfl,rfl⟩,
    (report (transferred b)).mpr (h.bit (v:=[true,false,false,true,true,false,false,true,true]) e)⟩

theorem late (e b : Nat) {i : Nat} (h : e+b≤i) : e+b<fake i := by
  have a : address i<2^address i := Nat.lt_two_pow_self
  have l : 2^address i≤fake i := by
    rw [fake,Queue.formula,Nat.mul_succ]
    omega
  unfold address command at *
  omega

theorem wrongLength (p : Plan.Target) (w : Word) (i : Nat) :
    queue p w (command i)≠short := by
  unfold queue command
  rw [show 12*i=4*(3*i) by omega,Siren.add,Siren.source]
  obtain ⟨j,u,g⟩ := Siren.blocks p 0 (Siren.plain w) (3*i)
  rw [g]
  intro z
  have d := congrArg List.length z
  rw [show short.length=10 from rfl] at d
  cases u with
  | nil => rw [Siren.freeze (by rfl)] at d;contradiction
  | cons a u =>
    cases a with
    | some b =>
      rw [Siren.opening,Seal.state] at d
      simp only [List.length_cons,Siren.length] at d
      omega
    | none =>
      rw [Siren.pulse,Seal.state] at d
      simp only [List.length_cons,Siren.length] at d
      omega

theorem offRoute {p : CTS.Program} {w : Word} (g : c.Loaded p)
    (a : c.E=Queue.launch 0 w) (z : (Path.state p w (command i)).tape≠short)
    (e : c.E+n=fake i) (j : Nat) : ¬Route c (shape p) j n := by
  intro h
  obtain ⟨u,rfl⟩ := h.age g a
  have r := (Path.reaches u).2
  rw [←a] at r
  obtain ⟨b,t⟩ := (c.parsed r ..).mp ((c.parsed e ..).mpr ⟨rfl,rfl⟩)
  have l : command i=j := by unfold address at b;omega
  subst j
  exact z t.symm

theorem unlimitedGhosts (p : Plan.Target) (w : Word) (b : Nat) :
    let c := infinite (Siren.target p).prog (Siren.encode w)
    ∃ i≥b,∃ n>b, c.parse (c.row n) (address i) short=true ∧
      Report (run c.x (c.P*n)) (spot c i n) ∧
      ∀j,¬Route c (shape (Siren.target p).prog) j n := by
  let c := infinite (Siren.target p).prog (Siren.encode w)
  let i := c.E+b
  obtain ⟨n,a⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (show c.E<fake i by
    have := late c.E b (i:=i) (Nat.le_refl _)
    omega))
  have l := late c.E b (i:=i) (Nat.le_refl _)
  have h := ghost (unlimited (Siren.target p).prog (Siren.encode w) i) (n:=n) a.symm
  exact ⟨i,by unfold i;omega,n,by omega,h.1,h.2,
    offRoute (fullLoaded _ _) rfl (wrongLength p w i) a.symm⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
