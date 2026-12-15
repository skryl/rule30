import Rule30.ForwardLoomPhaseRecover

/-! The external observer uses literal launch arithmetic at a
fixed strobe rate. These statements concern genuine launches. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch launchRead launchRead_correct)
open Focus.Path (state)
open Prefix (End)
open History (span)

def Visit.decode (v : Visit) : Nat × State :=
  launchRead program (launch 0 (Duel.raw v.m v.n v.b)+v.t/2^28)

def read (r : Int) (x : Bits) := (recover r x).map Visit.decode
def visit (m n : Nat) (b : Bool) (i : Nat) : Visit := ⟨m,n,b,stamp m n b i⟩

variable {m n i q : Nat} {b : Bool} {r : Int} {x : Row}

theorem decoded (h : Focus.Path.live program (Duel.raw m n b) i) :
    (visit m n b i).decode=(i,state program (Duel.raw m n b) i) := by
  obtain ⟨a,d⟩ := Focus.Path.reaches h
  rw [Visit.decode]
  dsimp only [visit]
  rw [clockTime,(calibrated m n b).1,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),d,
    launchRead_correct,←a,Nat.mul_div_cancel_left _ (by decide : 0<3)]

theorem readLaunch (p : (visit m n b i).Track x)
    (h : Focus.Path.live program (Duel.raw m n b) i)
    (a : span (Duel.size m n)≤q) :
    let v := visit m n b i
    read v.edge (History.sample x v.edge q)=some (i,state program (Duel.raw m n b) i) := by
  dsimp only
  rw [read,p.history a]
  exact congrArg some (decoded h)

theorem terminal {s : State} (h : simulation.Rel s x) :
    ∃ r,End x r ∧ ∃ i k,∀ q≥k,read r (History.sample x r q)=some (i,s) := by
  cases h with
  | launch m n b i h =>
    refine ⟨_,(visit m n b i).last,i,span (Duel.size m n),?_⟩
    intro q l
    exact readLaunch (visit m n b i).tracked h.live l

theorem single {s z : State} (h : simulation.Rel s x) (g : simulation.Rel z x) : s=z := by
  obtain ⟨r,u,i,k,f⟩ := terminal h
  obtain ⟨v,d,j,l,a⟩ := terminal g
  have e := f (k+l) (by omega)
  rw [u.unique d,a (k+l) (by omega)] at e
  exact (congrArg Prod.snd (Option.some.inj e)).symm

theorem perpetual (m i : Nat) (a : span (Duel.size m m)≤q) :
    let v := visit m m false i
    read v.edge (History.sample v.row v.edge q)=some (i,state program (Duel.raw m m false) i) :=
  readLaunch (visit m m false i).tracked (fun j _ => History.perpetual m j) a

end Rule30.SparseTag.Tuned
