import Rule30.MovingReelMarchTripleRead

/-!
A single repeating KEEP field loads the three input bits, then
returns the same triple every second pass. Its western period is
common to all eight inputs.
-/
namespace Rule30.MovingReel.March.Triple
open Echo (route Has)
open Drive (Program)
open Cache (keep)
open Center.Reverse (word)

def seed (a b c : Bool) : Row := fun j=>
  if j=26 then a else if j=29 then b else if j=32 then c else
    if 0≤j ∧ j<50 then (0xdfe92dd284a:Nat).testBit j.toNat else false

def setup (p : Row) (a b c : Bool) : Row := fun j=>if j<0 then p j else seed a b c j

def loop : Program := fun _=>some keep
def start (a b c : Bool) := Drive.boot loop (seed a b c)

variable {p : Row} {a b c : Bool} {z : Row}

theorem literal (p : Row) (a b c : Bool) :
    setup p a b c 26=a ∧ setup p a b c 29=b ∧ setup p a b c 32=c := by
  simp [setup,seed]

theorem independent (p : Row) (a b c : Bool) (j : Int) (f : j≠26) (g : j≠29) (h : j≠32) :
    setup p a b c j=setup p false false false j := by simp only [setup,seed,if_neg f,if_neg g,if_neg h]

theorem blank (p : Row) (a b c : Bool) (j : Int) (h : 50≤j) : setup p a b c j=false := by
  simp [setup,seed,show ¬j<0 by omega,show ¬j<50 by omega,show j≠26 by omega,
    show j≠29 by omega,show j≠32 by omega]

theorem ready (p : Row) (a b c : Bool) : Has (setup p a b c) (source a b c) := by
  change word (setup p a b c) 0 50=raw a b c
  rw [Center.words_equal (y:=seed a b c) (b:=0)
    (fun _ _=>by rw [setup,if_neg (by omega)])]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem bridge (u : Program) (e : u 0=some keep) :
    Drive.field u=Echo.field keep (Drive.field (Drive.rest u)) := by
  have eq (i : Nat) : Drive.pair u i=Echo.pair keep (Drive.field (Drive.rest u)) i := by
    induction i with
    | zero => rw [Drive.pair,Echo.pair,Drive.current e]
    | succ i ih => rw [Drive.back,Echo.back,ih]
  funext j
  rw [Drive.field,e,if_neg (by simp),Echo.field,Drive.current e,eq]

theorem fixed (n : Nat) : Drive.field loop=route (passes n) (Drive.field loop) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passes,List.replicate_succ,show route (keep::List.replicate n keep) (Drive.field loop)=
      Echo.field keep (route (passes n) (Drive.field loop)) from rfl,←ih]
    exact bridge loop rfl

theorem loaded (w : Echo.West z (route (passes 5) p)) (h : Has z (source a b c)) :
    Echo.West (station z 5) p ∧ Has (station z 5) (record a b c) :=
  load a b c w h

theorem running (a b c : Bool) (n : Nat) :
    Drive.West (station (start a b c) (5+2*n)) loop ∧
    Has (station (start a b c) (5+2*n)) (record a b c) := by
  have w : Echo.West (start a b c) (route (passes 5) (Drive.field loop)) := by
    rw [←fixed];exact Drive.loaded loop _
  have d := loaded w (ready (Drive.field loop) a b c)
  rw [fixed (2*n)] at d
  have f := hold a b c n d.1 d.2
  rw [Echo.compose,passes,List.length_replicate] at f
  exact f

theorem periodic :
    ∃s r : Nat,0<r ∧ s+r≤2^52 ∧
      ∀a b c j,j≤(-40:Int)-s → start a b c (j-r)=start a b c j := by
  let x : Row := fun j=>(code false false false).testBit j.toNat
  have h : Has (Drive.boot loop x) (record false false false) := by
    change word (Drive.boot loop x) 0 50=code false false false
    rw [Drive.startData];unfold x;decide +kernel
  have e : Drive.West (station (Drive.boot loop x) 0) (Drive.skip loop 0) := by
    rw [show station (Drive.boot loop x) 0=Drive.boot loop x by
      funext j;simp [station,ForwardLoom.Braid.view,position,run]]
    exact Drive.loaded loop _
  have f : Echo.West (Drive.boot loop x) (route [keep] (Drive.field loop)) := by
    rw [←show Drive.field loop=route [keep] (Drive.field loop) from fixed 1]
    exact Drive.loaded loop _
  have g : Drive.West (station (Drive.boot loop x) (0+1)) (Drive.skip loop (0+1)) :=
    (pass false false false f h).1
  obtain ⟨s,r,u,v,m⟩ := Drive.common (d:=1) (p:=loop) ⟨by decide,rfl⟩ e g
  exact ⟨s,r,u,v,fun a b c=>m (seed a b c)⟩

end Rule30.MovingReel.March.Triple
