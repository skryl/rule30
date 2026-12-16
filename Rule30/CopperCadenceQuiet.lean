import Rule30.CopperCadenceTime

/-! The received alarm predates completion of the alternative launch's first command. The isolated pin flip destroys every high parse in the selected reader. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word)

theorem busy : Chant.due (rig P n z) < visit P n z false 1 := by
  let w := (request n z).tail
  have a : request n z=true::w := rfl
  have e : (request n z).length=w.length+1 := congrArg List.length a
  have v : Chant.lengthAt n*16384≤2^(w.length+1) := by
    rw [←e,request,List.length_append,Chant.long,script,List.length_append,List.length_replicate,
      Weave.length,List.length_cons,Chant.lengthAt,show (16384:Nat)=2^14 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : Queue.Binary.elapsed (Chant.program P) (request n z) 1=Queue.Binary.cost (Chant.program P) 0 true w := by
    have w1 : state (Chant.program P) (request n z) 1=CTS.next
        (CTS.initial (Chant.program P) (true::w)) := rfl
    change Queue.Binary.elapsed (Chant.program P) (request n z) 1=_
    rw [Queue.Binary.elapsed,w1,a]
    change age 1 (w++Queue.Binary.emit (Chant.program P) 0 true)-age 0 (true::w)=_
    rw [←(Queue.Binary.crossed (Chant.program P) 0 true w).2,Nat.add_sub_cancel_left]

  have f : Queue.Binary.emit (Chant.program P) 0 true=
      [false,false,true,false,false,false,false,false,false,false,false,false] := by
    have k : Queue.phase (Chant.program P) (3*0)=⟨0,by change 0<8;decide⟩ := by
      apply Fin.ext
      simp [Queue.phase]
    rw [Queue.Binary.emit,Queue.production,if_pos rfl,k]
    rfl
  have c : body (Queue.Binary.emit (Chant.program P) 0 true)=4099 := by rw [f];decide

  have l := Chant.abundant n
  have b : 259*delta n+332≤Queue.Binary.elapsed (Chant.program P) (request n z) 1 := by
    rw [h,Queue.Binary.cost,c,show 0+1+w.length=w.length+1 by omega]
    unfold delta
    omega
  have g := Nat.mul_le_mul_left (rig P n z).period b
  rw [Nat.mul_add, Nat.mul_left_comm _ 259] at g
  have d : 0<(rig P n z).period := Nat.two_pow_pos _
  rw [Chant.due,Chant.links,Socket.tick,visit,show (rig P n z).elapsed=delta n from rfl,
    show input n z false=request n z from rfl]
  omega

theorem reject (q : Socket) (u v : Word) (k : Nat) {r : Word}
    (h : age 0 u+q.elapsed=age q.command (true::r))
    (f : Copper.flip (run (Chant.board q u) q.tick) (Chant.port q)=run (Chant.board q v) q.tick)
    (i : Nat) (w : Word) :
    ¬parse (Chant.reader q u) k
      (fun j => run (Chant.board q v) q.tick (j-Chant.base q+↑q.tick)) i (true::w)=true := by
  have a : (Chant.reader q u).E+q.elapsed=age q.command (true::r) := h
  refine Queue.Binary.noHead a ?_ i w
  have m := alignedSite q u
  have e (j : Int) :
      (Chant.reader q u).row q.elapsed j=run (Chant.board q u) q.tick (j-Chant.base q+↑q.tick) :=
    (Chant.physical q u _ j).symm
  constructor
  · dsimp only
    rw [e,m,←f,Copper.flip,if_pos rfl]
    intro g;exact (Bool.not_eq_self _).mp g
  intro j l
  dsimp only
  rw [e,←f,Copper.flip,if_neg (by omega)]

theorem veto (i : Nat) (w : Word) :
    let q := rig P n z
    let y : Row := fun j => run (row P n z false) q.tick (j-Chant.base q+↑q.tick)
    ¬parse (clock P n z true) (header P) y i (true::w)=true := by
  obtain ⟨_,r,_,a⟩ := Chant.meets P n
  exact reject (rig P n z) seedTape (request n z) (header P) (r:=r) a (exchange P n z) i w

end Rule30.Copper.Cadence
