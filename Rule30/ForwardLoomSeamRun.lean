import Rule30.ForwardLoomSeamCode

/-! Every row over all frames up to the first physical report.
An accepted last frame enters a permanent oscillator on the same row. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def Result (x : Row) (w : Word) : Option Nat → Prop
  | some i => Sent x (date i)
  | none => ∃z,Stable z ∧ Gap x (total w) (launch [] z)

private theorem advance {x y : Row} {b : Bool} {w : Word} {r : Option Nat}
    (h : Gap x 20 y) (g : Result y w r) : Result x (b::w) (r.map Nat.succ) := by
  cases r with
  | none =>
    obtain ⟨z,u,v⟩ := g
    have t : total (b::w)=20+total w := by rw [total,total,List.length_cons];omega
    exact ⟨z,u,t.symm ▸ h.trans v⟩
  | some i =>
    have e : date (i+1)=20+date i := by unfold date shift;omega
    change Sent x (date (i+1))
    exact e.symm ▸ Sent.prepend h (show Sent y (date i) from g)

theorem final_frame {x : Nat} {q : Bool} (h : Holds x (!q)) :
    Result (machine [] x) [] (first q []) := by
  obtain ⟨a,g,e⟩ := lock [] _ _ h
  rw [restBits] at e
  cases q
  · exact Sent.prepend e (trigger [] g empty)
  obtain ⟨b,_,f,u,_⟩ := enabled [] g empty
  exact ⟨b,f,e.trans u⟩

theorem respond {x : Nat} {q : Bool} (w : Word) (h : Holds x (!q)) :
    Result (machine w x) w (first q w) := by
  induction w generalizing q x with
  | nil => exact final_frame h
  | cons b w ih =>
    rw [first]
    split
    · rename_i f
      have m : b=true ∧ q=false := by simpa [hit] using f
      rcases m with ⟨rfl,rfl⟩
      obtain ⟨a,z,e⟩ := lock (true::w) _ false h
      exact Sent.prepend e (trigger (script w) z (sensor w))
    rename_i f
    obtain ⟨y,k,t⟩ := update h (Bool.eq_false_iff.mpr f)
    exact advance (t w) (ih k)

variable {w : Word} {i : Nat}

theorem report (h : first false w=some i) : Sent (seed w) (date i) := by
  have r := respond (q:=false) w rank
  rw [h] at r
  exact r

theorem tail (h : first false w=none) :
    ∃z,Stable z ∧ Gap (seed w) (total w) (launch [] z) := by
  have r := respond (q:=false) w rank
  rw [h] at r
  exact r

theorem silent (h : first false w=none) : ¬alarm.eventually (seed w) := by
  obtain ⟨z,g,u⟩ := tail h
  exact mt u.eventual.mp g.silent

theorem payload {z : Nat} (h : Stable z) : returned (launch [] z)=loop := by
  have u : ∀v∈A,v.testBit 0=false ∧ v.testBit 1=false ∧ v.testBit 2=true := by
    decide +kernel
  have e := u _ h
  have r := initial z 13
  change [false,z.testBit 0,z.testBit 1,z.testBit 2]=loop
  rw [r 0 (by decide),r 1 (by decide),r 2 (by decide),e.1,e.2.1,e.2.2]
  rfl

theorem state_at (h : first false w=none) (m : Nat) :
    ∃z,Stable z ∧ Gap (seed w) (total w+10*m) (launch [] z) := by
  induction m with
  | zero => exact tail h
  | succ m ih =>
    obtain ⟨z,a,f⟩ := ih
    obtain ⟨r,b⟩ := cycle a
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨_,b,f.trans r⟩

theorem continuing (h : first false w=none) (m : Nat) :
    returned (run (seed w) (total w+10*m))=loop := by
  obtain ⟨_,u,v⟩ := state_at h m
  rw [v.eq,payload u]

theorem physical (w : Word) :
    Halts CTS.next marked (start w) ↔ alarm.eventually (code.row w) := by
  rw [source,installed]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(report h).1.1⟩
  intro h
  cases u : first false w
  · exact False.elim (silent u h)
  exact ⟨_,rfl⟩

end Rule30.ForwardLoom.Seam
