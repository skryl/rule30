import Rule30.GridRevisitPhaseDelaySilent
import Rule30.HiddenFollowSeekAlarm

/-!
A variable-length prefix query. The least selected stored bit
starts a pulse. Each earlier slot contributes its own product of
two independent data bits to the delay. The stationary register
then writes the parity of that prefix. With no pulse the detector
remains silent forever.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Query
open HiddenFollow.Phase
open Bridge (Arrival)
open Seek (Bits selected Initial Stored)
open Ruler (frame)

def header := (List.replicate 5 [false,true]).flatten ++ List.replicate 11 true ++ [false]
def pad := List.replicate 20 false ++ (List.replicate 9 [true,false]).flatten
def plate (a b : Bool) := (List.replicate 73 (record a b)).flatten ++ pad
def gain (a b : Bool) := 147+(!(a && b)).toNat
def home (k : Nat) : Int := 24126+485418*↑k

def weight (a b : Bits) : Nat → Nat
  | 0 => 0
  | i+1 => weight a b i+(a i && b i).toNat

def beats (a b : Bits) : Nat → Nat
  | 0 => 0
  | i+1 => beats a b i+gain (a i) (b i)

def Ready (x : Row) (a b f z : Bits) :=
  Unary.Ahead x 0 18 loop ∧ Cold x 24126 4 header ∧
  ∀ i, Cold x (home (i+1)) 4 (plate (a i) (b i)) ∧
    (¬selected f z i → Stored x (home i) (f i)) ∧
    (selected f z i → Arrival x (home i) 4 State.base 6732)

theorem cap : distance header=24126 ∧ header.length=22 ∧ finish .base header=.low ∧
    6732+elapsed .base header=2482*10 := by decide +kernel

set_option maxRecDepth 25000 in
theorem unit (a b : Bool) : distance (plate a b)=453747 ∧ (plate a b).length=476 ∧
    finish .base (plate a b)=.base ∧ elapsed .base (plate a b)+23868=2482*gain a b := by
  cases a <;> cases b <;> decide +kernel

theorem stride (k : Nat) : home (k+1)-↑(453747:Nat)=home k+31671 := by
  unfold home
  omega

variable {x : Row} {a b f z : Bits} {k t : Nat}

theorem score (a b : Bits) (k : Nat) : beats a b k+weight a b k=148*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [beats,weight,gain]
    cases a k && b k <;> simp <;> omega

theorem result (a b : Bits) (k : Nat) :
    bit (10+beats a b k)=decide (weight a b k%2=0) := by
  have h := score a b k
  unfold bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem Ready.cross (h : Ready x a b f z) (l : ∀i,i<k → ¬selected f z i)
    (g : Arrival x (home k) 4 State.base t) :
    Arrival x 24126 4 State.base (t+2482*beats a b k) := by
  induction k generalizing t with
  | zero => simpa [home,beats] using g
  | succ k ih =>
    have d := g.go (h.2.2 k).1
    obtain ⟨u,w,q,m⟩ := unit (a k) (b k)
    rw [u,w,q,stride] at d
    have e := ((h.2.2 k).2.1 (l k (by omega))).pass
      (t:=t+elapsed State.base (plate (a k) (b k)))
      ⟨fun i b => (d.1 i b).rephase (by omega),d.2.1,by have := d.2.2;omega⟩
    have c := ih (fun i g => l i (by omega)) e
    rw [beats]
    rwa [show t+elapsed .base (plate (a k) (b k))+23868+2482*beats a b k=
      t+2482*(beats a b k+gain (a k) (b k)) by omega] at c

theorem Ready.active (h : Ready x a b f z) (g : Initial f z k) :
    In x 0 (10+beats a b k) := by
  have w := h.cross g.2 ((h.2.2 k).2.2 g.1)
  have d := w.go h.2.1
  obtain ⟨u,v,y,i⟩ := cap
  rw [u,v,y,show (24126:Int)-↑(24126:Nat)=0 by decide,
    show 6732+2482*beats a b k+elapsed State.base header=2482*(10+beats a b k) by omega] at d
  exact ⟨h.1,fun i b => (d.1 i b).rephase (by omega),d.2.1,by have := d.2.2;omega⟩

private theorem floor {j : Int} {p : Nat} {v : List Bool} (h : Cold x j p v)
    (n : v.length>0) : Border x (j-↑(distance v)) (p+13*v.length) := by
  cases v with
  | nil => contradiction
  | cons c v =>
    rw [Cold] at h
    have g : Cold x (j-↑(span c)) (p+13) (v++[]) := by simpa using h.2
    have s := g.bottom (exposed h.1)
    rw [distance,List.length_cons,
      show j-↑(span c+distance v)=j-↑(span c)-↑(distance v) by omega,
      show p+13*(v.length+1)=p+13+13*v.length by omega]
    exact s

private theorem base {k : Nat} {e : Bool}
    (h : Cold x (home k+31671) (4+t) (Seek.program e)) :
    Border x (home k) (4+t) := by
  obtain ⟨d,l,_⟩ := Seek.equal e
  have r := floor h (by omega)
  rw [d,l,show home k+31671-↑(31671:Nat)=home k by omega] at r
  exact r.rephase (by omega)

theorem Ready.idle (h : Ready x a b f z) (e : ∀i, ¬selected f z i) (t k : Nat) :
    Border (frame x t) (home k) (4+t) := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    apply base (e:=f k)
    apply ((h.2.2 k).2.1 (e k)).wait
    intro i y
    have c := (h.2.2 k).1.wait (t:=i) (fun n l => ih n (by omega) (k+1))
    obtain ⟨d,l,_⟩ := unit (a k) (b k)
    have u := floor c (by omega)
    rw [d,l,stride] at u
    exact u.rephase (by omega)

theorem Ready.inactive (h : Ready x a b f z) (e : ∀i, ¬selected f z i) : Sleep x 0 := by
  refine ⟨h.1,fun t => ?_⟩
  have u := h.2.1.wait (t:=t) (fun i _ => h.idle e i 0)
  obtain ⟨d,l,_⟩ := cap
  have s := floor u (by omega)
  rw [d,l,show (24126:Int)-↑(24126:Nat)=0 by decide] at s
  exact s.rephase (by omega)

def Signal (x : Row) := ∃t d, Scan.Mark (run x t) (-175) d

theorem Ready.decision (h : Ready x a b f z) : Signal x ↔ ∃k, selected f z k := by
  constructor
  · rintro ⟨t,d,m⟩
    exact Classical.byContradiction fun u =>
      (h.inactive (fun i g => u ⟨i,g⟩)).never t d m
  rintro ⟨k,g⟩
  obtain ⟨i,v⟩ := Seek.begins g
  exact ⟨_,_,((Scan.detected (h.active v)).2.1 _).mpr rfl⟩

theorem Ready.report (h : Ready x a b f z) (e : Initial f z k) :
    let t := time (10+beats a b k)
    let d := decide (weight a b k%2=0)
    (∀i,i<t → ∀u,¬Scan.Mark (run x i) (-175) u) ∧
    (∀u, Scan.Mark (run x t) (-175) u ↔ u=d) ∧
    Unary.Live (run x t) (-694) d loop ∧
    ∀n,run x (t+7484*n) (-175-2482*↑n)=(d ^^ !bit n) := by
  rw [←result]
  exact Scan.detected (h.active e)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Query
