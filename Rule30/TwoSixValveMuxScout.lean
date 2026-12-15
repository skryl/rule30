import Rule30.TwoSixValveMuxWrite

/-!
Drive the same routed line by constant true for online tap
discovery. The candidate walker carries an additional delay
line. Its buffered bit initializes the new phase on discovery.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Scout (Line Adjacent Found Sound Search)

def Ready (s : Board) (u : Line) (r : Tape) :=
  ∃ a, u.now=a+u.width ∧ Locked s r u.width a

def pulse (s : Board) (u : Line) (r : Tape) (t : Nat) :=
  if t=0 then true else
    routed (fun k => Scout.taps s u (u.now+k)) r (fun _ => true) u.width t

def latch (s : Board) (u : Line) (r : Tape) (t : Nat) (site : Int) : Tape :=
  fun j => if j=u.width then
    Pipe.shift (Pipe.live s site) 0 (pad u.width) (u.now+t) else r j

variable {s : Board} {u v : Line} {r : Tape} {a b t n : Nat} {j k : Int}

theorem oscillator (h : Sound s u) (g : Ready s u r) (t : Nat) :
    pulse s u r t=Scout.pulse s u t := by
  apply Bool.eq_iff_iff.mpr
  rw [h.period]
  by_cases e : t=0
  · rw [e];exact ⟨fun _ => Nat.dvd_zero _,fun _ => rfl⟩
  obtain ⟨a,x,l⟩ := g
  rw [pulse,if_neg e,mapped (y:=physical s u.now) (by
    intro i j b
    rw [Scout.taps,h.sites _ b];rfl)]
  by_cases y : t<u.width
  · rw [before y]
    exact iff_of_false (by decide) (fun z => by
      have := Nat.le_of_dvd (by omega) z
      have := Nat.lt_two_pow_self (n:=u.width)
      omega)
  rw [←Nat.sub_add_cancel (Nat.le_of_not_lt y),output h.good l (by omega),eq_self,true_and]
  rw [show u.now+(t-u.width)-a=t by omega,Nat.sub_add_cancel (by omega)]

theorem previous (e : Search s u j a t k) :
    ∃ b, Adjacent s u b t ∧ Line.read s u k t≠Line.read s u k b := by
  induction e with
  | found g h => exact ⟨_,g,h⟩
  | move _ _ _ ih => exact ih

theorem candidate (h : Sound s u) (e : Adjacent s u b t) (j : Int) :
    latch s u r t j u.width=
      Pipe.shift (Pipe.live s j) (u.now+b) (pad u.width) (t-b) := by
  have l := e.unique (h.adjacent e.1)
  have p := Nat.lt_two_pow_self (n:=u.width)
  rw [l,latch,if_pos rfl]
  have x : u.now+b≤u.now+(b+2^u.width)-pad u.width := by unfold pad;omega
  have f := Pipe.armed_late (Pipe.live s j) _ (pad u.width) _ x
  rw [Nat.sub_add_cancel (by unfold pad;omega),show u.now+(b+2^u.width)-(u.now+b)=b+2^u.width-b by omega] at f
  exact f.symm

theorem added (h : Sound s u) (g : Ready s u r) (e : Search s u (u.prev-1) 0 t j) :
    Ready s (Scout.add s u t j) (latch s u r t j) := by
  obtain ⟨a,x,l⟩ := g
  have f := (h.period _).mp e.arrived
  have y := (e.unique h.find).2
  subst j
  have z := (aligned h.good l _).mpr f
  refine ⟨a+t,?_,?_⟩
  · simp only [Scout.add];omega
  intro i b
  simp only [Scout.add] at b
  rw [latch]
  by_cases d : i=u.width
  · subst i
    have q := fits u.width
    rw [if_pos rfl,show u.now+t=a+t+slot u.width+pad u.width by unfold pad;omega,
      Pipe.passes,Nat.zero_add]
    rfl
  rw [if_neg d]
  exact z _ (by omega)

theorem boot : Ready s Scout.start (fun _ => false) :=
  ⟨0,rfl,fun _ l => False.elim ((Nat.not_lt_zero _) l)⟩

theorem armed (h : Calibrated s) (x : Found s n u) : ∃ r, Ready s u r := by
  induction x with
  | empty => exact ⟨_,boot⟩
  | more e g ih =>
    obtain ⟨r,l⟩ := ih
    obtain ⟨t,j,y,rfl⟩ := g
    exact ⟨_,added (e.sound h).1 l y⟩

end Rule30.Two.Six.Valve.Mux
