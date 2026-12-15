import Rule30.CompassBellApertureSevenShoreChip

namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner datum marked Via cells copyTo parts Config)
open Scan (binary lag)

variable {s : Row} {d m k : Nat}

theorem sample {s : Row} (d : Nat) (h : query s=true) :
    line (step s) (d+1) (d+3)=binary (s 3) true := by
  simp only [query,Bool.and_eq_true,Bool.not_eq_true'] at h
  rw [line,show (↑(d+3:Nat):Int)-↑(d+1:Nat)=2 by omega,
    decide_eq_true (by omega : d+3≤d+1+2),step,show (2:Int)-1=1 by decide,
    show (2:Int)+1=3 by decide,h.1,h.2]
  cases s 3 <;> rfl

theorem writePass (σ : Device) (s : Row) (d n : Nat) :
    Via σ (report s d n) 1 (parts n (write s d)) 1
      (cells n (fun i => copyTo 28 (line (step s) (d+1) i))) := by
  induction n with
  | zero =>
    rw [report,if_neg (by omega)]
    exact Well.via ((scanner σ).empty 1)
  | succ n ih =>
    rw [Well.more,Well.longer,write]
    by_cases h : n=d+3 ∧ query s
    · obtain ⟨rfl,z⟩ := h
      rw [report,if_neg (by omega)] at ih
      rw [if_pos ⟨rfl,z⟩,report,if_pos ⟨by omega,z⟩,sample d z]
      simpa only [Bool.xor_false] using (Well.issue σ (s 3) false).pre ih
    have p : report s d (n+1)=report s d n := by
      unfold report
      by_cases q : query s
      · have v : n≠d+3 := fun l => h ⟨l,q⟩
        simp [q,show d+3<n+1 ↔ d+3<n by omega]
      simp [q]
    rw [if_neg h,p]
    exact ih.post (Well.constant _ _ _)

theorem Window.endPhase (h : Window s d m) (u : m≤2^k) :
    Well.lastPhase k m (line s d)=1 := by
  have l := h.short
  have a := (Scan.decode (k:=k) (i:=m-1) (line s d) (by omega)).1
  rw [show Scan.period k-1=Scan.period k-2+1 by have := Scan.positive k;omega,
    Scan.power,Scan.D,lag,if_pos (by omega),h.quiet _ (by omega),h.quiet _ (by omega)] at a
  rw [Well.lastPhase]
  have f : Scan.accum (Scan.power Scan.P (line s d) (Scan.period k-2)) m=0 := by
    conv => lhs;arg 2;rw [show m=m-1+1 by omega]
    rw [Scan.accum,a];rfl
  rw [f];rfl

theorem Window.outputs (h : Window s d m) (σ : Device) :
    Via σ (if query s then some (s 3,false) else none) 1
      (parts m (Well.result σ 28 (line s d))++Well.blanks 28) 1
      (cells (m+2) (fun i => copyTo 28 (line (step s) (d+1) i))) := by
  have l := h.short
  have v := writePass σ s d (m+2)
  simp only [report,and_iff_right (by omega : d+3<m+2)] at v
  rw [Well.more,Well.more] at v
  have z (i : Nat) (u : m≤i) : write s d i=[datum 28 0] := by
    rw [write,if_neg (by omega),h.advance.quiet _ (by omega)]
  rw [z m (by omega),z (m+1) (by omega),List.append_assoc] at v
  rw [show Well.result σ 28 (line s d)=write s d by exact funext (h.localCell σ)]
  exact v

def Stable (σ : Device) (s : Row) (d m k : Nat) :=
  (scanner σ).state 0 (Well.board k m 28 (line s d))

def Advance (σ : Device) (s : Row) (a z : Config σ) :=
  ∃ l c,0<l ∧ (scanner σ).Clear a l c ∧
    Well.Journey σ (if query s then some (s 3,false) else none) c z

theorem Window.epoch (h : Window s d m) (σ : Device) (u : m≤2^k) :
    Advance σ s (Stable σ s d m k) (Stable σ (step s) (d+1) (m+2) (k+1)) := by
  have a := Well.rounds σ u 28 (line s d)
  rw [h.endPhase u,Well.issued,←Scan.twice] at a
  obtain ⟨l,p,x⟩ := a
  have y := Well.reset σ (k+1) _ _ _ (h.outputs σ)
  simp only [List.append_assoc] at x y
  exact ⟨l,_,p,x,y⟩

end Rule30.Watched.Control.Seven.Edge.Shore
