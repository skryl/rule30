import Rule30.CompassBellApertureSevenSoundOscillator

/-! A repeatedly armed inlet on the same period-533 field. Its
single-site rhythm has isolated lows at four phases. The first high
on its immediate east neighbor at any one of those phases makes
two consecutive lows on the oscillator. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def pulse (t : Nat) := (0x15d7:Nat).testBit (t%13)
abbrev active (t : Nat) := t%13=3 ∨ t%13=5 ∨ t%13=9 ∨ t%13=11
def low (x : Row) := x (-31)=false ∧ step x (-31)=false
def hears (x : Row) := ∃i,low (run x i)
def ready (x : Row) := ∀i : Nat,x (-31-↑i)=Canal.ground 0 (31+i)
def steady (x : Row) := ∀i,run x i (-31)=pulse i
def asks (x : Row) (i : Nat) := active i ∧ run x i (-30)=true
def inlet : Detector := ⟨-31,[false,true],by decide⟩
def alarm : Detector := ⟨-32,[false,false],by decide⟩

structure Error (x : Row) (t : Nat) : Prop where
  positive : 0<t
  before : ∀i<t,run x i (-31)=pulse i
  high : pulse t=true
  pair : low (run x (t-1))

private def line (x : Row) (t : Nat) := ∀i : Nat,x (-31-↑i)=Canal.ground t (31+i)

variable {x : Row} {t : Nat}

theorem eligibility (t : Nat) : active t ↔ pulse t=false := by
  have h : ∀i : Fin 13,active i.val ↔ pulse i.val=false := by decide +kernel
  have a := h ⟨t%13,by omega⟩
  simp only [active,pulse,Nat.mod_mod] at a
  exact a

theorem isolated (t : Nat) (l : pulse t=false) : pulse (t+1)=true := by
  have g : ∀j : Fin 13,pulse j.val=false → pulse (j.val+1)=true := by decide +kernel
  have a := g ⟨t%13,by omega⟩
  simp only [pulse,Nat.mod_mod,show (t%13+1)%13=(t+1)%13 by omega] at a
  exact a l

theorem period (t : Nat) : pulse (t+13)=pulse t := by
  rw [pulse,pulse,show (t+13)%13=t%13 by omega]

theorem least (n : Nat) (l : 0<n) (u : n<13) :
    ∃ j<13,pulse j≠pulse (j+n) := by
  have g : ∀ k : Fin 13,k.val≠0 → ¬∀ j : Fin 13,pulse j.val=pulse (j.val+k.val) :=
    by decide +kernel
  apply Classical.byContradiction;intro a
  apply g ⟨n,u⟩ (Nat.ne_of_gt l)
  intro j;apply Classical.byContradiction;intro q
  exact a ⟨j.val,j.isLt,q⟩

theorem inlet_iff (x : Row) : inlet.fires x ↔ x (-31)=false ∧ x (-30)=true := by
  constructor
  · intro h;exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩⟩
  rintro ⟨a,b⟩ ⟨i,l⟩
  change i<2 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | _+2 => omega

theorem alarm_iff (x : Row) : Two.alarm.fires x ↔ x (-32)=false ∧ x (-31)=false := by
  constructor
  · intro h;exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩⟩
  rintro ⟨a,b⟩ ⟨i,l⟩
  change i<2 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | _+2 => omega

theorem initial (h : Lower x 0 0) : ready x := by
  intro i
  rw [show (-31:Int)-↑i=0-↑(31+i:Nat) by omega,h]

private theorem read (g : line x t) : x (-31)=pulse t := by
  have e := g 0
  rw [Int.natCast_zero,Int.sub_zero] at e
  exact e

private theorem along (g : line x t) (i : Nat) :
    step x (-31-↑(i+1:Nat))=Canal.ground (t+1) (31+(i+1)) := by
  let y := Canal.lay 0 t 0
  have p : Lower y 0 t := Canal.lower _ _ _
  have q := p.next (by intro f;have a:=f.2;rw [show y=Canal.lay _ _ _ by rfl,Canal.top] at a;contradiction)
  rw [←q,step,step,show (-31:Int)-↑(i+1:Nat)-1= -31-↑(i+2:Nat) by omega,
    show (-31:Int)-↑(i+1:Nat)+1= -31-↑i by omega,g,g,g,
    show (0:Int)-↑(31+(i+1):Nat)-1=0-↑(31+(i+2):Nat) by omega,
    show (0:Int)-↑(31+(i+1):Nat)+1=0-↑(31+i:Nat) by omega,p,p,p]

private theorem east (g : line x t) :
    step x (-31)=if active t then !x (-30) else pulse (t+1) := by
  have a : ∀i : Fin 13,∀v : Bool,localRule (Canal.ground i.val 32) (pulse i.val) v=
      if active i.val then !v else pulse (i.val+1) := by decide +kernel
  have k := a ⟨t%13,by omega⟩ (x (-30))
  simp only [Canal.ground,Canal.field,pulse,active,Nat.mod_mod,
    show (t%13+1)%13=(t+1)%13 by omega] at k
  rw [step,show (-31:Int)-1= -31-↑(1:Nat) by omega,g,read g]
  exact k

private theorem waiting (h : ready x) (a : ∀i<t,¬asks x i) : line (run x t) t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have g := ih (fun i l => a i (by omega))
    intro i
    cases i
    · rw [run,Int.natCast_zero,Int.sub_zero,east g]
      change (if active t then _ else _) = pulse (t+1)
      split
      · rename_i l
        have e : run x t (-30)=false := Bool.eq_false_iff.mpr (fun y => a t (by omega) ⟨l,y⟩)
        rw [e,isolated t ((eligibility _).mp l)];rfl
      rfl
    exact along g _

theorem held (h : ready x) (a : ∀i,¬asks x i) : steady x :=
  fun _ => read (waiting h (fun i _ => a i))

theorem receive (h : ready x) (a : ∀i<t,¬asks x i) (p : asks x t) : Error x (t+1) := by
  have g := waiting h a
  have e := (eligibility t).mp p.1
  refine ⟨by omega,fun i l => read (waiting h (fun j u => a j (by omega))),isolated t e,?_⟩
  rw [Nat.add_sub_cancel]
  exact ⟨(read g).trans e,by rw [east g,if_pos p.1,p.2];rfl⟩

private theorem intact (h : ready x) (a : ∀i≤t,run x i (-31)=pulse i) :
    line (run x t) t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have g := ih (fun i l => a i (by omega))
    intro i
    cases i
    · rw [Int.natCast_zero,Int.sub_zero]
      exact a _ (by omega)
    exact along g _

private theorem apart (h : line x t) : ¬Two.alarm.fires x := by
  have a : ∀i : Fin 13,Canal.ground i.val 32=false → pulse i.val=true := by decide +kernel
  have e := a ⟨t%13,by omega⟩
  simp only [Canal.ground,Canal.field,pulse,Nat.mod_mod] at e
  intro g
  obtain ⟨l,r⟩ := (alarm_iff x).mp g
  exact Bool.false_ne_true (r.symm.trans ((read h).trans (e ((h 1).symm.trans l))))

theorem Error.first (h : Error x t) : hears x ∧ ∀i,i+1<t → ¬low (run x i) := by
  refine ⟨⟨_,h.pair⟩,?_⟩
  rintro i l ⟨g,u⟩
  have f : run x (i+1) (-31)=false := u
  rw [h.before _ (by omega)] at g f
  exact Bool.false_ne_true (f.symm.trans (isolated i g))

theorem Error.lost (h : Error x t) (d : 13≤t) :
    run x t (-31)=false ∧ run x (t-13) (-31)=true ∧
    ∀i,i+13<t → run x (i+13) (-31)=run x i (-31) := by
  have e : run x (t-1+1) (-31)=false := h.pair.2
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at e
  refine ⟨e,?_,?_⟩
  · rw [h.before _ (by omega),←period,Nat.sub_add_cancel d,h.high]
  intro i l
  rw [h.before _ l,h.before _ (by omega),period]

theorem clear (h : ready x) (a : ∀i≤t,run x i (-31)=pulse i) :
    ¬Two.alarm.fires (run x t) := apart (intact h a)

theorem inspect (h : ready x) (a : ∀i≤t,run x i (-31)=pulse i) :
    (low (run x t) ↔ asks x t) ∧ (inlet.fires (run x t) ↔ asks x t) := by
  have e := intact h a
  rw [low,asks,inlet_iff,read e,east e,←eligibility]
  by_cases l : active t
  · simp [l]
  simp [l]

theorem Error.request (z : ready x) (h : Error x t) :
    asks x (t-1) ∧ inlet.fires (run x (t-1)) ∧
    ∀i,i+1<t → ¬asks x i ∧ ¬inlet.fires (run x i) := by
  have l := h.positive
  have g := inspect z (t:=t-1) (fun i a => h.before i (by omega))
  refine ⟨g.1.mp h.pair,g.2.mpr (g.1.mp h.pair),?_⟩
  intro i e
  have u := inspect z (t:=i) (fun j a => h.before j (by omega))
  exact ⟨fun a => h.first.2 i e (u.1.mpr a),fun a => h.first.2 i e (u.1.mpr (u.2.mp a))⟩

theorem steady.safe (h : ready x) (q : steady x) :
    ¬hears x ∧ ¬inlet.eventually x ∧ ¬Two.alarm.eventually x := by
  have a : ¬hears x := by
    rintro ⟨i,g,u⟩
    have f : run x (i+1) (-31)=false := u
    rw [q] at g f
    exact Bool.false_ne_true (f.symm.trans (isolated i g))
  refine ⟨a,?_,?_⟩
  · rintro ⟨i,e⟩
    have w := inspect h (t:=i) (fun j _ => q j)
    exact a ⟨i,w.1.mpr (w.2.mp e)⟩
  rintro ⟨i,e⟩
  exact clear h (fun j _ => q j) e


theorem filled (h : ready x) (a : ∀i<t,¬asks x i) (v : Bool) :
    let y := Rotor.Front.Pair.Compass.Queue.Tower.trial (run x t) (-30) v
    (low y ↔ active t ∧ v=true) ∧ (inlet.fires y ↔ active t ∧ v=true) := by
  intro y
  have g := waiting h a
  have l : line y t := by
    intro i
    unfold y
    rw [Rotor.Front.Pair.Compass.Queue.Tower.trial,if_neg (by omega),g]
  have z : y (-30)=v := by simp [y,Rotor.Front.Pair.Compass.Queue.Tower.trial]
  rw [low,inlet_iff,read l,east l,z,←eligibility]
  by_cases u : active t
  · simp [u]
  simp [u]

theorem listen (h : ready x) :
    (inlet.eventually x ↔ ∃i,asks x i) ∧
    (hears x ↔ ∃i,asks x i) ∧ (steady x ↔ ∀i,¬asks x i) := by
  by_cases u : ∃i,asks x i
  · obtain ⟨j,g⟩ := u
    have first : ∃t,(∀i<t,¬asks x i) ∧ asks x t := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases q : ∀i<j,¬asks x i
        · exact ⟨_,q,g⟩
        exact Classical.byContradiction fun k => q (fun i l r => k (ih i l r))
    obtain ⟨t,a,p⟩ := first
    have f := receive h a p
    have w := f.first.1
    exact ⟨iff_of_true ⟨_,(f.request h).2.1⟩ ⟨j,g⟩,
      iff_of_true w ⟨j,g⟩,iff_of_false (fun r => (r.safe h).1 w) (fun r => r j g)⟩
  have a := held h (fun i r => u ⟨i,r⟩)
  exact ⟨iff_of_false (a.safe h).2.1 u,iff_of_false (a.safe h).1 u,
    iff_of_true a (fun i r => u ⟨i,r⟩)⟩

open Plan.Packed (join pack pack_bit pack_lt)

set_option maxHeartbeats 2400000 in
private theorem exclusion : ∀z : Fin 512,
    let value := join 1 9 0xbd z.val
    value.testBit 9=false →
    (Packet.evolve value 2).testBit 7=false →
    (Packet.evolve value 6).testBit 3=false →
    (Packet.evolve value 8).testBit 1=false := by decide +kernel

/-- Phase eleven is sensitive to a direct trial, but it cannot
host the first request in an unedited trajectory. -/
theorem natural (h : ready x) (a : ∀i<t,¬asks x i) (p : asks x t) :
    t%13=3 ∨ t%13=5 ∨ t%13=9 := by
  rcases p.1 with q|q|q|q
  · exact .inl q
  · exact .inr (.inl q)
  · exact .inr (.inr q)
  let k := t-8
  have e : k%13=3 := by unfold k;omega
  have r := waiting (t:=k) h (fun i l => a i (by unfold k at l;omega))
  have g : ∀i : Fin 9,(0xbd:Nat).testBit i.val=Canal.ground 3 (31+(8-i.val)) :=
    by decide +kernel
  have w : Packet.Has (run x k) (-39) 9 0xbd := by
    intro i l
    rw [show (-39:Int)+↑i= -31-↑(8-i:Nat) by omega,r,Canal.ground,Canal.field,e]
    exact g ⟨i,l⟩
  let data := fun i : Nat => run x k ((-39:Int)+↑(9:Nat)+↑i)
  have f : Packet.Has (run x k) ((-39:Int)+↑(9:Nat)) 9 (Plan.Packed.pack data 9) := by
    intro i l
    rw [Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and]
  let z : Fin 512 := ⟨_,Plan.Packed.pack_lt data 9⟩
  have u := w.append f
  have readAt (i : Nat) (l : i≤8) :
      (Packet.evolve (join 1 9 0xbd z.val) i).testBit (9-i)=run x (k+i) (-30) := by
    have b := u.after (m:=10-i) i (by omega)
    rw [run_add,show (-30:Int)= -39+↑i+↑(9-i:Nat) by omega]
    exact b (9-i) (by omega)
  have lowAt (i : Nat) (l : i≤6) (b : active (k+i)) :
      (Packet.evolve (join 1 9 0xbd z.val) i).testBit (9-i)=false := by
    rw [readAt i (by omega)]
    exact Bool.eq_false_iff.mpr (fun y => a (k+i) (by unfold k;omega) ⟨b,y⟩)
  have le := exclusion z (lowAt 0 (by omega) (by unfold active;omega))
    (lowAt 2 (by omega) (by unfold active;omega))
    (lowAt 6 (by omega) (by unfold active;omega))
  have yes := readAt 8 (by omega)
  rw [show k+8=t by unfold k;omega,p.2] at yes
  exact False.elim (Bool.false_ne_true (le.symm.trans yes))
end Rule30.Watched.Control.Seven.Edge.Sound.Two
