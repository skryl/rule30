import Rule30.CompassBellApertureSevenShoalChip

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Time scanner datum marked Via cells copyTo parts Config)
open Scan (binary lag)

variable {s : Row} {w : Field} {t : Time} {d m k : Nat}

theorem sample {s : Row} (w : Field) (d : Nat) (h : query w s=true) :
    line w (step s) (d+1) (d+3)=binary (output w s) true := by
  rw [line,show (↑(d+3:Nat):Int)-↑(d+1:Nat)=2 by omega,
    decide_eq_true (by omega : d+3≤d+1+2),step,show (2:Int)-1=1 by decide,
    show (2:Int)+1=3 by decide,store]
  unfold query request at h
  unfold output message Field.mode
  cases g : w.sensor with
  | watch => cases a : s 1 <;> cases b : s 2 <;> cases c : s 3 <;> simp [g,a,b,c,localRule] at h ⊢ <;> rfl
  | triple z =>
    simp [g] at h
    rw [h.1,h.2]
    cases z <;> cases s 3 <;> rfl

theorem writePass (σ : Device w) (t : Time) (s : Row) (d n : Nat) :
    Via σ (report w s d n) 1 (parts n (write w t s d)) 1
      (cells n (fun i => copyTo (labels (w.next t) i) (line w (step s) (d+1) i))) := by
  induction n with
  | zero =>
    rw [report,if_neg (by omega)]
    exact Well.via ((scanner σ).empty 1)
  | succ n ih =>
    rw [Well.more,Well.longer,write]
    by_cases h : n=d+3 ∧ query w s
    · obtain ⟨rfl,z⟩ := h
      rw [report,if_neg (by omega)] at ih
      rw [if_pos ⟨rfl,z⟩,report,if_pos ⟨by omega,z⟩,sample w d z]
      simpa only [Bool.xor_false] using (Well.issue σ (output w s) false).pre ih
    have p : report w s d (n+1)=report w s d n := by
      unfold report
      by_cases q : query w s
      · have v : n≠d+3 := fun l => h ⟨l,q⟩
        simp [q,show d+3<n+1 ↔ d+3<n by omega]
      simp [q]
    rw [if_neg h,p]
    exact ih.post (Well.constant _ _ _)

theorem Window.endPhase (h : Window w t s d m) (u : m≤2^k) :
    Well.lastPhase k m (line w s d)=1 := by
  have l := h.short
  have a := (Scan.decode (k:=k) (i:=m-1) (line w s d) (by omega)).1
  rw [show Scan.period k-1=Scan.period k-2+1 by have := Scan.positive k;omega,
    Scan.power,Scan.D,lag,if_pos (by omega),h.quiet _ (by omega),h.quiet _ (by omega)] at a
  rw [Well.lastPhase]
  have f : Scan.accum (Scan.power Scan.P (line w s d) (Scan.period k-2)) m=0 := by
    conv => lhs;arg 2;rw [show m=m-1+1 by omega]
    rw [Scan.accum,a];rfl
  rw [f];rfl

theorem Window.outputs (h : Window w t s d m) (σ : Device w) :
    Via σ (if query w s then some (output w s,false) else none) 1
      (parts m (result σ (labels t) (line w s d))++Well.blanks 28) 1
      (cells (m+2) (fun i => copyTo (labels (w.next t) i) (line w (step s) (d+1) i))) := by
  have l := h.short
  have v := writePass σ t s d (m+2)
  simp only [report,and_iff_right (by omega : d+3<m+2)] at v
  rw [Well.more,Well.more] at v
  have z (i : Nat) (u : m≤i) : write w t s d i=[datum 28 0] := by
    rw [write,if_neg (by omega),h.advance.quiet _ (by omega),labels,if_neg (by omega)]
  rw [z m (by omega),z (m+1) (by omega),List.append_assoc] at v
  rw [show result σ (labels t) (line w s d)=write w t s d by exact funext (h.localCell σ)]
  exact v

def Stable (σ : Device w) (t : Time) (s : Row) (d m k : Nat) :=
  (scanner σ).state 0 (board k m (labels t) (line w s d))

def Advance (σ : Device w) (s : Row) (a z : Config σ) :=
  ∃ l c,0<l ∧ (scanner σ).Clear a l c ∧
    Well.Journey σ (if query w s then some (output w s,false) else none) c z

theorem Window.epoch (h : Window w t s d m) (σ : Device w) (u : m≤2^k) :
    Advance σ s (Stable σ t s d m k) (Stable σ (w.next t) (step s) (d+1) (m+2) (k+1)) := by
  have a := rounds σ u (labels t) (line w s d)
  rw [h.endPhase u,issued,←Scan.twice] at a
  obtain ⟨l,p,x⟩ := a
  have y := reset σ (k+1) _ _ _ (h.outputs σ)
  simp only [List.append_assoc] at x y
  exact ⟨l,_,p,x,y⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
