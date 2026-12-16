import Rule30.PentaInputCue
import Rule30.PentaInputOr

/-! Local copy out of an arbitrary source film, with optional losses.
The source mask may erase a bit, never create a new high. -/
namespace Rule30.Penta.Slant.Difference.Input.Rail
set_option Elab.async false

def inject (l : Line) (x pass : Film) : Rail := fun t n =>
  let i := point n
  if entry n ∧ cue l t i=some (l.phase,8) then x t i && pass t i else false
def read (l : Line) (x : Film) : Bits := fun k => x (l.send k) (l.source k)
def ring (l : Line) (x pass : Film) := driven (inject l x pass)
def all : Film := fun _ _ => true

variable {l : Line} (x pass : Film)

theorem tapped (h : l.phase<l.size) :
    Taps l (keep (read l x) (read l pass)) (inject l x pass) := by
  intro t n
  simp only [inject,keep,read]
  constructor
  · split
    · rename_i v
      obtain ⟨e,y⟩ := v
      obtain ⟨k,rfl,g⟩ := (sourceMark _ h _ _).mp y
      rw [g]
      intro a
      exact ⟨k,a,rfl,(actual _ _).mp ⟨e,g⟩⟩
    intro b;contradiction
  rintro ⟨k,y,rfl,rfl⟩
  have v := (actual (l.block k) (lag (l.block k))).mpr rfl
  have w := (dates l k).1
  rw [if_pos ⟨v.1,(sourceMark _ h _ _).mpr ⟨k,rfl,w⟩⟩,w];exact y

theorem route (h : l.phase<l.size) {k t n : Nat} (f : Flight l k t n) :
    carry (inject l x pass) t n=
      (x (l.send k) (l.source k) && pass (l.send k) (l.source k)) :=
  (tapped x pass h).literal f

theorem noLoss (h : l.phase<l.size) :
    Taps l (read l x) (inject l x all) := by
  have t := tapped x all h
  have v : keep (read l x) (read l all)=read l x := by
    funext k;simp [keep,read,all]
  rwa [v] at t

theorem result (h : l.phase<l.size) :
    alarm (ring l x pass) ↔ ∃k,read l x k=true ∧ read l pass k=true := by
  rw [ring,(tapped x pass h).exact]
  simp only [keep,Bool.and_eq_true]

theorem signal (h : l.phase<l.size) :
    alarm (ring l x all) ↔ ∃k,x (l.send k) (l.source k)=true :=
  (noLoss x h).exact

end Rule30.Penta.Slant.Difference.Input.Rail
