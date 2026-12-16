import Rule30.TrackChimeFrostStripResult

/-! A real pair of high cells moves west across every clean Frost
contact. An active difference interrupts this pair. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def lane (n j d : Nat) : Int := ↑n-↑(j/2:Nat)-↑(j%2:Nat)+↑d
def echo (x : Row) (n j d : Nat) := run x (n+j/2+d) (lane n j d)

theorem nextHigh {x : Row} {a : Int} (h : Center.Edge x a) (t : Nat) (l : 0<t) :
    run x t (a-↑t+1)=true := by
  cases t with
  | zero => contradiction
  | succ t =>
    have g := h.after t
    rw [run,show a-↑(t+1:Nat)+1=a-↑t by omega,Rule30.step,
       g.2 _ (by omega),g.1]
    rfl

theorem front {x : Row} (h : Center.Edge x 15) (j d : Nat) (l : d≤8) :
    run x (j/2+d) (-↑j+↑(j/2+d:Nat))=decide (d=8) := by
  by_cases a : d=8
  · subst d
    rw [decide_eq_true rfl]
    by_cases e : j%2=1
    · rw [show -↑j+↑(j/2+8:Nat)=(15:Int)-↑(j/2+8:Nat) by omega]
      exact (h.after _).1
    rw [show -↑j+↑(j/2+8:Nat)=(15:Int)-↑(j/2+8:Nat)+1 by omega]
    exact nextHigh h _ (by omega)
  rw [decide_eq_false a]
  exact (h.after _).2 _ (by omega)

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem source (n : Nat) (g : Slate.start p w n=true) (y : Int) (h : 0<y) :
    Pulse.Signal (row p w) n y false := by
  by_cases a : n=0
  · subst n;simp [Pulse.Signal,Ruler.frame,run]
  obtain ⟨r,b,e,l⟩ := split _ _ _ g (by omega)
  have s := pulse p w r b l
  rw [←e] at s
  exact ⟨by rw [Bool.xor_false];exact s.2 _ (by omega),fun i k => s.2 _ (by omega)⟩

theorem signal (n j : Nat) (g : on p w n j=true) :
    Pulse.Signal (row p w) n (-↑j) (bit p w j n) := by
  have a (k : Nat) (e : on p w n k=true) : Slate.start p w n=true := by
    induction k with
    | zero => exact e
    | succ k ih => exact ih ((Bool.and_eq_true _ _).mp e).1
  by_cases z : n=0
  · subst n
    have h : bit p w j 0=false := direct p w 0 j false (by simp [Pulse.Signal,Ruler.frame,run])
    rw [h]
    simp [Pulse.Signal,Ruler.frame,run]
  obtain ⟨r,b,e,l⟩ := split _ _ _ (a j g) (by omega)
  have s := pulse p w r b l
  rw [←e] at s
  have u := (runTo _ _ _ _ _ e l j).mp g
  rw [bit,window _ _ _ _ _ e l j u]
  by_cases h : j=addr p w r
  · rw [h,decide_eq_true rfl];exact s
  rw [decide_eq_false h]
  exact ⟨by rw [Bool.xor_false];exact s.2 _ (by omega),fun i k => s.2 _ (by omega)⟩

theorem samples (n j d : Nat) (g : on p w n j=true) (l : d≤8) :
    echo (row p w) n j d=(decide (d=8) ^^ bit p w j n) := by
  have h := Pulse.edge (signal p w n j g) (j/2+d)
  rw [front (edge p w) j d l] at h
  rw [echo,Nat.add_assoc,show lane n j d=Pulse.column n (-↑j) (j/2+d) by
    unfold lane Pulse.column;omega]
  exact h

theorem clean (n j d : Nat) (g : on p w n (j+1)=true) (l : d≤8) :
    echo (row p w) n j d=decide (d=8) := by
  rw [on,Bool.and_eq_true,Bool.not_eq_true'] at g
  rw [samples p w n j d g.1 l,bit,g.2,Bool.xor_false]

theorem contact (n j d : Nat) (g : out p w j n=true) (l : d≤8) :
    echo (row p w) n j d=decide (d<8) := by
  rw [out,Bool.and_eq_true] at g
  rw [samples p w n j d g.1 l,bit,g.2,Bool.xor_true]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end Rule30.TrackChime.Frost.Flight
