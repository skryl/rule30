import Rule30.TrackSpoolSpindleAxleDialRun
import Rule30.TrackSpoolSpindleAxleBankAlarm

/-!
Supply the literal tape at tick zero and allow the original eight-phase
command to launch the resulting controller. The register position and
start date are independent of the entire tape, including its length.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame background)
open Watch.Four.Rail (Same)
open Bank (Entry eval Boot)
open Station (Beats)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

def initial (j : Int) : Program → Row
  | [] => Weighted.initial j 0 []
  | c::w => fun i =>
    if i<j-↑(size c) then initial (j-↑(size c)) w i
    else (bits c).testBit (i-(j-↑(size c))).toNat

def port (T : Nat) := Bank.port T 0
def pads (n : Nat) := List.replicate n (Part.op Weighted.pad)
def plant (x : Row) (T : Nat) (w : List Entry) : Row := fun i =>
  if i<port T then initial (port T) (script w) i else x i
def beginAt (T : Nat) := Bank.beginAt T 0
def register (T : Nat) := Bank.register T 0
def endAt (T n : Nat) := beginAt T+(span n+Bank.endTime)
def target (T n : Nat) := Bank.stop (line (register T) n)
def receiver (x : Row) (T : Nat) (w : List Entry) (n : Nat) :=
  Station.instrument (view (plant x T w) (target T w.length)) (endAt T w.length) n

variable {x : Row} {j : Int} {T L : Nat} {w : List Entry} {v : Program} {b : Bool}

theorem stockReady (j : Int) (v : Program) : Tape (initial j v) j v := by
  induction v generalizing j with
  | nil => exact (Weighted.initialized j 0 []).tape
  | cons c v ih =>
    rw [Tape]
    refine ⟨?_,(ih _).copy (fun _ l => if_pos l)⟩
    intro i l
    simp only [initial]
    rw [if_neg (by omega),show (j-↑(size c)+↑i-(j-↑(size c))).toNat=i by omega]

theorem installed (x : Row) (T : Nat) (w : List Entry) :
    Tape (plant x T w) (port T) (script w) := (stockReady _ _).copy (fun _ l => if_pos l)

theorem addPads (h : Tape x j v) (a : j%20=0) (n : Nat)
    (p : ∀i,j≤i → i<j+20*↑n → x i=background i) :
    Tape x (j+20*↑n) (pads n++v) := by
  induction n with
  | zero => simpa [pads] using h
  | succ n ih =>
    rw [pads,List.replicate_succ,List.cons_append,Tape,
      show size (.op Weighted.pad)=20 by rfl,
      show j+20*↑(n+1)-↑(20:Nat)=j+20*↑n by omega]
    refine ⟨?_,ih (fun i l e => p _ l (by omega))⟩
    intro i l
    rw [p _ (by omega) (by omega),Ruler.background,
      show ((j+20*↑n+↑i)%20).toNat=i by omega]
    rfl

theorem safe (h : Boot x T L b) (w : List Entry) :
    Tape (frame (plant x T w) T) (port T) (script w) := by
  have d := Bank.distances T 0
  have g := h.2.1
  have f := addPads (installed x T w) (by unfold port Bank.port;omega) (Bank.guard T) (by
    intro i l a
    rw [plant,if_neg (by omega)]
    exact h.1 i (by change i<Bank.fence T 0 at a;omega))
  apply (installed x T w).copy
  intro i l
  have z : 12*(T/12)=T := by unfold Beats at g;omega
  have t := Bank.steady f.stable.1 (T/12) i (by unfold port at *;unfold Bank.fence at d;omega)
  rwa [z] at t

theorem clean (x : Row) (T : Nat) (w : List Entry) (t : Nat) :
    ∀i,port T≤i → frame (plant x T w) t i=frame x t i :=
  Ruler.same (fun _ l => if_neg (by omega)) t

theorem launch (h : Boot x T L b) (w : List Entry) :
    Start (frame (plant x T w) T) 0 (Ruler.pulse (!b)) (pads (Bank.gap T 0)++script w) := by
  have r : port T+20*↑(Bank.gap T 0)=0 := by unfold port Bank.port;omega
  have p := addPads (safe h w) (by unfold port Bank.port;omega) (Bank.gap T 0) (by
    intro i l z
    rw [clean _ _ _ _ _ l]
    have v := left h.2.2 i (by omega)
    rwa [view,Int.zero_add] at v)
  rw [r] at p
  refine ⟨p,?_⟩
  intro i l
  rw [clean _ _ _ _ _ (by omega)]
  exact h.2.2.1.reg i l

theorem padsScore (g : Nat) (q : Weighted.Q) :
    time (pads g) q=12*g ∧ cells (pads g)=20*g ∧ finish (pads g) q=q := by
  induction g with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ g ih =>
    rw [pads,List.replicate_succ,←pads,time,cells,finish,
      show ticks (.op Weighted.pad) q=12 by rfl,show change (.op Weighted.pad) q=q by rfl,
      show size (.op Weighted.pad)=20 by rfl,ih.1,ih.2.1,ih.2.2]
    exact ⟨by omega,by omega,rfl⟩

theorem loaded (h : Boot x T L b) (w : List Entry) :
    State (frame (plant x T w) (beginAt T)) (register T) b w := by
  have s := Start.skip (pads (Bank.gap T 0)) (launch h w)
  have z := padsScore (Bank.gap T 0) (Ruler.pulse (!b))
  rw [z.1,z.2.1,z.2.2,←Ruler.add,show (0:Int)-↑(20*Bank.gap T 0:Nat)=port T by
    unfold port Bank.port;omega] at s
  rw [beginAt,Bank.beginAt,Ruler.add]
  exact enter s

theorem ordered (T n : Nat) :
    T<beginAt T ∧ beginAt T<endAt T n ∧ target T n<register T ∧ register T<0 := by
  have p := (Bank.ordered T 0).2.2.2
  have q := (Bank.ordered T 0).1
  unfold endAt beginAt target Bank.stop line register Bank.endTime
  omega

theorem aligned (g : Beats T) (n : Nat) : Beats (endAt T n) := by
  unfold Beats at g ⊢
  unfold endAt beginAt Bank.beginAt Bank.gap span Bank.beginTime Bank.endTime
  omega

theorem blank (h : Boot x T L b) (w : List Entry) (u : Nat) (l : T≤u) :
    Pulse.Blank (frame (plant x T w) u) L := by
  intro i e
  rw [clean _ _ _ _ _ (by have := (Bank.distances T 0).2.2;unfold port;omega),
    ←Nat.add_sub_of_le l,Ruler.add]
  exact Pulse.front h.2.2.2 _ _ e

theorem output (h : Boot x T L b) (w : List Entry) :
    Launch (frame (plant x T w) (endAt T w.length))
      (target T w.length) L (!(eval w b)) := by
  have g := (loaded h w).out
  rw [←Ruler.add] at g
  exact ⟨g,blank h w _ (by have := ordered T w.length;omega)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial
