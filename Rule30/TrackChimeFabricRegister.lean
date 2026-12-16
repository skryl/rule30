import Rule30.TrackChimeFabricDigits

/-! One finite writer state. Inactive candidate filters may tick in
parallel, but only the latched filter's output is ever used. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word)
open Divider (Wire Bus Action)
set_option Elab.async false
set_option maxHeartbeats 400000

abbrev Port (p : CTS.Program) := Bool × Fin p.size
def port {p : CTS.Program} (z : Bus p) (n : Nat) : Port p := (z.wire n,z.mode n)

structure Register (p : CTS.Program) where
  decision : Option (Action p)
  octave : Oct
  digits : ∀k,Digits (p.rules k)
  storage : Fin p.size → Option Bool → Fin 529 → Bool

instance (p : CTS.Program) : Small (Register p) := by
  refine onto (fun z : Option (Action p) × Oct × (∀k,Digits (p.rules k)) ×
    (Fin p.size → Option Bool → Fin 529 → Bool) =>
    Register.mk z.1 z.2.1 z.2.2.1 z.2.2.2) ?_
  intro a
  exact ⟨(a.decision,a.octave,a.digits,a.storage),rfl⟩

def fresh (p : CTS.Program) : Register p :=
  ⟨none,zeroDigit,fun k => blank (p.rules k),fun _ _ _ => false⟩

variable {p : CTS.Program}

def weigh (r : Register p) (k : Fin p.size) (b : Option Bool) (x : Bool) : Bool :=
  match b with
  | none => x && decide ((r.octave : Fin 8).val=0)
  | some false => x
  | some true => visible (p.rules k) (r.digits k) x

def chooseAction (r : Register p) (color : Fin 3) (g : Sieve.Flag) (v : Port p) :=
  match r.decision with
  | some a => some a
  | none => if v.1 then some (Action.mk (p:=p) v.2 g.expired (Sieve.symbol color g.label)) else none

def incoming (r : Register p) (g : Sieve.Flag) (x : Bool)
    (k : Fin p.size) (b : Option Bool) (d : Fin 529) :=
  if g.active then
    if d.val=0 then weigh r k b x else r.storage k b ⟨d.val-1,by omega⟩
  else r.storage k b d

def cycle (r : Register p) (color : Fin 3) (g : Sieve.Flag) (v : Port p) : Register p :=
  ⟨chooseAction r color g v,addDigit r.octave v.1,
    fun k => fill (p.rules k) (r.digits k) v.1,incoming r g v.1⟩

def outlet (r : Register p) (color : Fin 3) (g : Sieve.Flag) (v : Port p) : Port p :=
  match chooseAction r color g v with
  | none => (false,v.2)
  | some a =>
    if a.install then
      (g.active && r.storage a.k a.command
        ⟨Sieve.count a.command-1,by have := Sieve.finite a.command;omega⟩,Drum.rotate p a.k)
    else (v.1,a.k)

def alarm (r : Register p) (color : Fin 3) (g : Sieve.Flag) (v : Port p) :=
  v.1 && r.decision.isNone && g.expired && (Sieve.symbol color g.label).isNone

variable (p : CTS.Program) (w : Word) (u : Nat) (z : Bus p) (n : Nat)

def frozen : Register p :=
  ⟨Divider.latch z.wire (Divider.sense p w u z) n,position z.wire n,
    fun k => bank (p.rules k) z.wire n,
    fun k b d => Divider.rack (Sieve.stream p w u) (Divider.filter (p.rules k) b z.wire)
      n d.val⟩

theorem reset : frozen p w u z 0=fresh p := by
  simp only [frozen,fresh,empty]
  rfl

theorem weight (k : Fin p.size) (b : Option Bool) :
    weigh (frozen p w u z n) k b (z.wire n)=Divider.filter (p.rules k) b z.wire n := by
  cases b with
  | none => rfl
  | some b =>
    cases b
    · rfl
    exact readout _ _ _

theorem store (k : Fin p.size) (b : Option Bool) (d : Fin 529) :
    incoming (frozen p w u z n) (Sieve.lamp p w n u) (z.wire n) k b d=
      (frozen p w u z (n+1)).storage k b d := by
  rw [incoming,weight]
  simp only [frozen,Divider.rack,Sieve.stream]

theorem decided :
    chooseAction (frozen p w u z n) (Sieve.residue (Sieve.rim p w))
      (Sieve.lamp p w n u) (port z n)=Divider.latch z.wire (Divider.sense p w u z) (n+1) := by
  rw [chooseAction,Divider.latch]
  simp only [frozen]
  cases Divider.latch z.wire (Divider.sense p w u z) n <;> rfl

theorem timed :
    cycle (frozen p w u z n) (Sieve.residue (Sieve.rim p w))
      (Sieve.lamp p w n u) (port z n)=frozen p w u z (n+1) := by
  have a : incoming (frozen p w u z n) (Sieve.lamp p w n u) (z.wire n)=
      (frozen p w u z (n+1)).storage := by
    funext k b d
    exact store p w u z n k b d
  rw [cycle,decided]
  simp only [port,a]
  simp only [frozen,advanced,forward]

theorem send :
    outlet (frozen p w u z n) (Sieve.residue (Sieve.rim p w))
      (Sieve.lamp p w n u) (port z n)=port (Divider.shift p w u z) n := by
  have a : chooseAction (frozen p w u z n) (Sieve.residue (Sieve.rim p w))
      (Sieve.lamp p w n u) (port z n)=Divider.latch z.wire (Divider.sense p w u z) (n+1) := decided p w u z n
  rw [outlet,a]
  simp only [port,Divider.shift,Divider.emit]
  cases Divider.latch z.wire (Divider.sense p w u z) (n+1) with
  | none => rfl
  | some v =>
    have e : Sieve.count v.command≠0 := by
      cases v.command with
      | none => decide
      | some b => cases b <;> decide
    simp only [Divider.gate,Divider.delay,if_neg e]
    rfl

theorem notify :
    alarm (frozen p w u z n) (Sieve.residue (Sieve.rim p w))
      (Sieve.lamp p w n u) (port z n)=Divider.ring p w u z n := rfl

end Rule30.TrackChime.Fabric
