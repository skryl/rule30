import Rule30.PentaTollSwiftWakeJoin

/-!
The four toggle rows use one finite periodic installation. For
comparison the original stationary NAND receiver accepts exactly the
same nonnegative cells. At its first return the moving register holds
both candidate results simultaneously. A continued supply of high
pickups on the NAND receiver suffices for an unlimited register there
too. Its eight explicit low digits need no pickup hypothesis.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (evolve)
open Transit.Front (Rays)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

def input (w : List Bool) := seed (w[0]?.getD false) (w[1]?.getD false)
def machine := Diagonal.Packets.Spatial.encode (seed false false) 69537 139074 17 input

theorem installed (w : List Bool) : machine.row w=input w := by
  have d : Determined (seed false false) (-1-↑(69537:Nat)) 139074 := by
    apply determines (t:=69537) (s:=0) (d:=69537) (by decide) (by decide)
    intro j l
    have a := (initial false false marks).west 0 (j+69537) (by omega)
    rw [right,right,Int.ofNat_zero,Int.add_zero]
    exact a
  apply d.encoded (n:=69537) (m:=17) (f:=input) w
  · intro i l
    rw [input,seed,install,if_pos l,seed,install,if_pos l]
  intro i l
  exact (layout _ _).empty _ (by omega)

theorem literal (q b : Bool) : machine.row [q,b]=seed q b := installed [q,b]

theorem size (w : List Bool) :
    (machine.data w).length+machine.left.bits.length≤69537+17+2^139074 := by
  unfold machine
  exact Diagonal.Packets.Spatial.budget (seed false false) 69537 139074 17 input w

def reflected (q b : Bool) : Row := fun i =>
  if i<0 then Bounce.Pulse.p.tape i else seed q b i

theorem reflected.loaded (q b : Bool) : Loaded (reflected q b) q b := by
  intro j
  rw [reflected,if_neg (by omega)]
  exact layout _ _ _

theorem reflected.active (q b : Bool) : Bounce.Pulse.Active (reflected q b) := by
  refine ⟨q,b,?_,?_⟩
  · intro i l
    rw [reflected,if_pos l]
  intro i l
  rw [reflected,if_neg (by omega),seed,install,if_neg (by omega),if_pos (by omega),
    show ((0:Int)+↑i).toNat=i by omega]

variable {x : Row} {q b : Bool}

private theorem together (q b : Bool) :
    (evolve (word q b) 161).testBit 4=(!q) ∧
    (evolve (word q b) 161).testBit 5=(!(q && b)) ∧
    (evolve (word q b) 161).testBit 6=(!(q || b)) := by
  cases q <;> cases b <;> decide +kernel

theorem Loaded.parallel (e : Loaded x q b) (k : Nat) :
    let t := 69537*(256*k+1)
    Ruler.frame x t 4=(!q) ∧ Ruler.frame x t 5=(!(q && b)) ∧
    Ruler.frame x t 6=(!(q || b)) := by
  dsimp only
  obtain ⟨a,c,d⟩ := together q b
  rw [show 69537*(256*k+1)=161+256*(69537*k+271) by omega,
    e.repeats _ _ 4 (by decide),e.repeats _ _ 5 (by decide),e.repeats _ _ 6 (by decide)]
  exact ⟨(e.bit 161 4).trans a,(e.bit 161 5).trans c,(e.bit 161 6).trans d⟩

theorem phase (q b : Bool) : seed q b 5=q := by
  cases q <;> cases b <;> decide +kernel

theorem simultaneous (q b : Bool) :
    run (seed q b) 69537 5=run (seed q b) 69537 69541 ∧
    run (reflected q b) 69537 5=run (reflected q b) 69537 69542 := by
  have f := (layout q b).parallel 0
  have g := (reflected.loaded q b).parallel 0
  constructor
  · have v : run (seed q b) 69537 5=(!seed q b 5) := (initial q b marks).step.2
    rw [v,phase]
    exact f.1.symm
  rw [(reflected.active q b).feedback,(reflected.loaded q b).physical.1]
  exact g.2.1.symm

theorem sync (q b : Bool) (k : Nat) :
    let t := 69537*(256*k+1)
    run (seed q b) t 5=Ruler.frame (seed q b) t 4 := by
  have h : Ready (seed q b) := initial _ _ _
  have a (j : Nat) : run (seed q b) (69537*(2*j+1)) 5=(!q) := by
    induction j with
    | zero => rw [show 69537*(2*0+1)=69537 by decide,h.step.2,phase]
    | succ j ih =>
      have e (i : Nat) :
          run (seed q b) (69537*(i+1)) 5=(!run (seed q b) (69537*i) 5) := by
        rw [Nat.mul_succ,run_add]
        exact (h.all i).step.2
      rw [show 2*(j+1)+1=2*j+1+1+1 by omega,e,e,ih,Bool.not_not]
  have u := a (128*k)
  rw [show 2*(128*k)+1=256*k+1 by omega] at u
  exact u.trans ((layout q b).parallel k).1.symm

theorem reflected.west (h : Bounce.Pulse.Active x) (k : Nat) :
    West (run x (69537*k)) := by
  have a := h.always k
  obtain ⟨_,_,z⟩ := a.advance.1
  obtain ⟨_,_,w⟩ := a
  exact fun i l => (z.base i l).trans (w.base i l).symm

theorem reflected.high (h : Bounce.Pulse.Active x) {k : Nat}
    (v : run x (69537*k) 4=true) : Change x k := by
  have a := (h.always k).advance.2
  rw [Change,run_add,a,v]
  cases run x (69537*k) 5 <;> decide

theorem reflected.digits (q b : Bool)
    (v : ∀ j, ∃ k, j≤k ∧ run (reflected q b) (69537*k) 4=true) :
    ∃ r, Rays (reflected q b) 1 r ∧ Rays (reflected q b) 69537 r := by
  have h := reflected.active q b
  have e := (reflected.loaded q b).empty
  have a : Live (reflected q b) := by
    intro j
    obtain ⟨k,l,s⟩ := v j
    exact ⟨k,l,reflected.high h s⟩
  obtain ⟨r,u,_⟩ := Wake.digits (reflected.west h) e a
  exact ⟨r,unit u e,u⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
