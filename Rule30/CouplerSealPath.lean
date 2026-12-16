import Rule30.CouplerSealMove

/-! Unbounded transition invariant on the tagged installation. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Queue (cost production crossed body limit skip)
open Queue.Fast (shape fetchRaw fetched)
open Queue.Flare.Focus (agedLoaded)
open Queue.Flare.Focus.Path (state elapsed successor reaches)
open Current (reader)

open Queue.Flare.Focus (cfg)

theorem ongoing (P u : Word) (k : Nat)
    (h : Queue.Flare.Focus.Path.live (prog P) (Weave.input u) (k+1)) :
    let c := reader (label P u) u
    let n := elapsed (prog P) (Weave.input u) k
    let s := state (prog P) (Weave.input u) k
    c.State s n ∧ c.parse (c.row n) (3*k) s.tape=true ∧
      ∃t,0<t ∧ (∀d,Move c (shape (prog P)) (c.row n) d ↔ d=t) ∧
        n+t=elapsed (prog P) (Weave.input u) (k+1) ∧ c.State (CTS.next s) (n+t) := by
  let p := prog P
  let w := Weave.input u
  let c := reader (label P u) u
  have g : Queue.Flare.Focus.Path.live p w (k+1) := h
  have e : c.E=launch 0 w := rfl
  obtain ⟨v,r⟩ := reaches (p:=p) (w:=w) (k:=k) (fun j l => h j (by omega))
  rw [←e] at r
  have f := (reaches g).2
  rw [←e,successor,show 3*(k+1)=3*k+3 by omega] at f
  have z := g k (by omega)
  obtain ⟨b,y,s⟩ : ∃ b y,state p w k=cfg p (3*k) (b::y) := by
    cases a : state p w k with
    | mk q l =>
      rw [a] at v z
      cases l
      · exact False.elim (z rfl)
      exact ⟨_,_,by rw [cfg,←v]⟩
  dsimp only
  refine ⟨⟨3*k,v,r⟩,(c.parsed r ..).mpr ⟨rfl,rfl⟩,?_⟩
  rw [s,Queue.Flare.Focus.step] at f
  rw [s] at r
  change c.E+elapsed p w k=launch (3*k) (b::y) at r
  change c.E+elapsed p w (k+1)=launch (3*k+3) (y++production p (3*k) b) at f
  rw [←(crossed ..).2,←r] at f
  have q : elapsed p w k+cost p (3*k) b y=elapsed p w (k+1) := by omega
  refine ⟨_,(crossed ..).1,move P u r,q,?_⟩
  change c.State (CTS.next (state p w k)) (elapsed p w k+cost p (3*k) b y)
  rw [q,←successor]
  exact ⟨_,(reaches g).1,(reaches g).2⟩

end Rule30.Coupler.Seal
