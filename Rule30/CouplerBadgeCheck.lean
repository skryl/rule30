import Rule30.CouplerBadgeView

/-! No launch, strobe index, age, or pre-wake count is supplied.
The test is a finite set of finite words for each proposed input.
All eastern positions pass exactly their own input. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)

def Fits (x : Row) (a : Int) (w : Word) :=
  ∃v,v<2^(tag w).length ∧
    ∀i≤(tag w).length,run x i a=run (frame (top (tag w)) v) i 0

def Accepts (x : Row) (a : Int) (w : Word) :=
  ∃t,Wake x a t ∧ Fits (run x t) a w

def fits (w : Word) (samples : Nat → Bool) :=
  (List.range (2^(tag w).length)).any fun v =>
    (List.range ((tag w).length+1)).all fun i =>
      samples i == run (frame (top (tag w)) v) i 0

theorem computes (w : Word) (x : Row) (a : Int) :
    fits w (fun i => run x i a)=true ↔ Fits x a w := by
  simp only [fits,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,
    Nat.lt_succ_iff,Fits]

variable {x y : Row} {u w : Word} {a b : Int} {t v : Nat}

theorem tell (h : At x a u t) (k : At y b w v)
    (l : ∀i≤6*min u.length w.length+4,run x i a=run y i b) : u=w := by
  let p := t%2^(tag u).length
  let q := v%2^(tag w).length
  apply decode (t:=p) (v:=q)
      (x:=top (tag u)) (y:=top (tag w)) (fun _ _ => rfl) (fun _ _ => rfl)
  apply suffix (Pulse.dark (pale _) _).2 (Pulse.dark (pale _) _).2
  intro i r
  rw [←copy h i (by rw [width];omega),←copy k i (by rw [width];omega)]
  exact l _ r

theorem matchesAt (h : At x a u t) (w : Word) : Fits x a w ↔ w=u := by
  constructor
  · rintro ⟨v,_,g⟩
    have y : At (frame (top (tag w)) v) 0 w v := by
      intro i _
      rw [slide,Int.add_zero]
    exact tell y h (fun i r => (g i (by rw [width];omega)).symm)
  rintro rfl
  exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),copy h⟩

theorem accepts (h : At x a u t) (b : Int) (l : a≤b) (w : Word) :
    Accepts x b w ↔ w=u := by
  let d := (b-a).toNat
  have e : a+↑d=b := by unfold d;omega
  have y := wake h d
  have q := later h d
  rw [e] at y q
  constructor
  · rintro ⟨r,z,g⟩
    rw [Chorus.unique z y] at g
    exact (matchesAt q w).mp g
  intro m
  exact ⟨_,y,(matchesAt q w).mpr m⟩

end Rule30.Coupler.Badge
