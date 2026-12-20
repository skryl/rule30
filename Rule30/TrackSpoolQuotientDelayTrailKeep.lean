import Rule30.TrackSpoolQuotientDelayTrailRead

/-!
Give every observation in cell coordinates. The complete serial
schedule survives a change anywhere in the finite western panel
or to its east at contact. Consequently this schedule alone
cannot constitute a data channel from the new writes.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Format
variable (f : Format)

def Keeps (x : Row) (i : Nat) (w : Word) := ∀k (l : k<w.length),x (f.ray (i+k))=w[k]

def value (x : Row) (i n : Nat) := (List.range n).map (fun k => x (f.ray (i+k)))

theorem recover {x : Row} {i : Nat} {w : Word} (h : f.Keeps x i w) :
    f.value x i w.length=w := by
  apply List.ext_getElem
  · simp [value]
  intro k _ l
  simp [value,h k l]

variable {x : Row} {i m : Nat} {w : Word}

theorem visible (h : m<f.cap i) (t : Nat) (l : t≤f.hold) (q : f.Track x i m w) :
    f.Keeps (frame x t) i w := by
  intro k u
  induction w generalizing k i m with
  | nil => simp at u
  | cons b w ih =>
    rw [Track] at q
    cases k with
    | zero =>
      have e := q.2.1.event
      have r := f.delayed i m h
      rw [Nat.add_zero,e.1 _ (Nat.lt_of_le_of_lt l r),q.1,List.getElem_cons_zero]
    | succ k =>
      rw [List.getElem_cons_succ,show i+(k+1)=i+1+k by omega]
      exact ih (f.shift i m h b) q.2.2 _ (by simpa using u)

theorem shield (h : m<f.cap i) (q : f.Track x i m w) (j : Int) (l : -↑f.panel.width≤j)
    (e : Bool) : f.Track (put x j e) i m w := by
  induction w generalizing i m with
  | nil => trivial
  | cons b w ih =>
    rw [Track] at q ⊢
    obtain ⟨a,⟨c,d,g⟩,r⟩ := q
    have z : f.ray i+↑(f.tap i-f.panel.edge m:Nat)<j := by
      unfold ray
      unfold Panel.edge at c ⊢
      omega
    refine ⟨?_,⟨c,?_,?_⟩,ih (f.shift i m h b) r⟩
    · rw [put,if_neg (by omega),a]
    · rw [put,if_neg (by omega),d]
    intro k p u
    rw [put,if_neg (by omega),g _ p u]

/-- The previously stored bits determine the date. -/
theorem indexed (h : m<f.cap i) (q : f.Track x i m w) (k : Nat) (l : k<w.length) :
    ∃v,v<f.cap (i+k) ∧
    f.date i m+k*f.hold≤f.date (i+k) v ∧
    Read x (f.ray (i+k)) (f.date (i+k) v) w[k] := by
  induction w generalizing k i m with
  | nil => simp at l
  | cons b w ih =>
    rw [Track] at q
    cases k with
    | zero =>
      rw [List.getElem_cons_zero,Nat.add_zero,Nat.zero_mul,Nat.add_zero,←q.1]
      exact ⟨m,h,Nat.le_refl _,q.2.1.event⟩
    | succ k =>
      rw [List.getElem_cons_succ,show i+(k+1)=i+1+k by omega]
      obtain ⟨v,r,u,z⟩ := ih (f.shift i m h b) q.2.2 k (by simpa using l)
      have := f.stride i m h b
      exact ⟨v,r,by rw [Nat.succ_mul];omega,z⟩

end Format
end Rule30.TrackSpool.Quotient.Delay.Trail
