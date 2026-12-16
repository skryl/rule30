import Rule30.CanalSpareDrain

namespace Rule30.Copper.Spare.DrainWire
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
open Plan (Target)
variable (p : Target) (w : Word) (j n : Nat)
local notation "q" => Chime.device p w (Chime.command j)
local notation "v" => Chime.input (Chime.source p w)
local notation "s" => link (q) n
local notation "z" => seed (q) (v) n
local notation "tape₀" => Chime.tape (Chime.sender p) (Chime.source p w) (Chime.command j)

/-! Exact loss and alarm statements. The mask is only a
diagnostic. The ordinary run launches from the moving rank. -/
theorem cofinite : Prism.Yes p w ↔ ∃k,∀i≥k,Heard p w i n :=
  (Chime.cofinite p w).trans (exists_congr fun _ => forall_congr' fun i =>
      forall_congr' fun _ => (Chime.threshold p w i).trans (exactHit p w i n).symm)

theorem quiet (h : ¬Prism.Yes p w) (i : Nat) :
    ¬hit (run (row p w j n) i) 0 := by
  have k : decision p w j=false := by
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨r,t⟩ := (Chime.threshold p w j).mpr ((gate p w j).mp g)
    exact Chime.noFalse p w h j r t
  exact ((s).normal _ (wiring p w j n).1).2.2 k i

theorem real (h : Heard p w j n) :
    let a := clock (q) (v) n
    Flag.front (tape₀) ∧ Queue.Binary.parse a (q).width (a.row (q).elapsed)
        (q).command (tape₀)=true ∧
    a.tap ((q).command+1)+↑(q).tick=(s).lead 0 ∧
    a.row (q).elapsed (a.tap ((q).command+1))=true ∧
    ∀k u,¬Queue.Binary.parse a (q).width (trial (q) (v) n) k (false::u)=true := by
  have e := (exactHit p w j n).mp h
  have g := (Chime.localAlarm (Chime.sender p) (Chime.source p w) j).mp
    ((Chime.threshold p w j).mpr e)
  obtain ⟨u,d⟩ := g
  have f : Flag.front (tape₀) := by
    rw [Chime.atPin _ _ d]
    exact ⟨false::false::Chime.spell (u++[none]),rfl⟩
  obtain ⟨r,l⟩ := tap _ _ n (balance p w j)
  refine ⟨f,(executed p w j n (q).command).2.1,l,r.trans ((gate p w j).mpr e),?_⟩
  obtain ⟨y,k⟩ := f
  have a := balance p w j
  rw [k] at a
  exact noRead (q) (v) n (w:=true::true::false::y) a

theorem delivered (h : Heard p w j n) :
    First (z) 0 (s).report ∧ Broken (run (z)) 0 ((s).report+1) ∧
    (∀i,¬hit ((s).cutLead (z) 0 i) 0) ∧
    ∀t,0<t → t<(s).span →
      run (z) ((s).time+t) ((s).lead t)=true ∧
      run (z) ((s).time+t) ((s).lead t+1)=true ∧
      (s).Good true ((s).cutLead (z) t) := by
  obtain ⟨a,b,c⟩ := wiring p w j n
  rw [(gate p w j).mpr ((exactHit p w j n).mp h)] at a b
  obtain ⟨l,r⟩ := ((s).normal _ a).2.1 rfl
  refine ⟨l,r,((s).toggle _ a b c).2 rfl,?_⟩
  intro t ht lt
  obtain ⟨f,g⟩ := (s).duplicate true a b ht lt
  exact ⟨f,g,((s).eraseLead a b ht lt).2⟩

end Rule30.Copper.Spare.DrainWire
