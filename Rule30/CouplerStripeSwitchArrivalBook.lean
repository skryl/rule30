import Rule30.CouplerStripeSwitchArrivalCarry

/-! Eight constant packets suffice for the entire four-way race.
No computation on the other offers is needed to load one of them. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (frame code field evaluate)

def index (p : Bool × Bool) (q : Bool) := 4*p.1.toNat+2*p.2.toNat+q.toNat

def book : Nat → Nat
  | 0 => 0x3ff0496b2217fea086434c2fdde3c59d600ff5a811c76
  | 1 => 0x3d8bcc775cbf61a28d6ec87eff45e8e6ef6f6d9880db086
  | 2 => 0x3d8bcc775cbf61a28d6ecbc4ff45e8e6c4cf6d9880db086
  | 3 => 0x3ff0496b2217fea086434e2fdde3c59d400ff5a811c76
  | 4 => 0x3d8bcc775d0261a28d6ec87eff45e8e6c4cf6d9880db086
  | 5 => 0x3ff0496b2317fea086434c2fdde3c59d400ff5a811c76
  | 6 => 0x3ff0496b2217fea086434c2fdde3c59d400ff5a811c76
  | _ => 0x3d8bcc775cbf61a28d6ec87eff45e8e6c4cf6d9880db086

def startAt (n : Nat) (p : Bool × Bool) (q : Bool) :=
  980*n+140+280*(p.1 ^^ p.2 ^^ q).toNat

theorem verified (p : Bool × Bool) (q : Bool) :
    let c := packet p q
    index p q<8 ∧ shift c.2=280*(p.1 ^^ p.2 ^^ q).toNat ∧
      (frame c.1 (phase c.2))%2^249=book (index p q) := by
  cases p
  decide +revert +kernel

theorem literalPacket (a : Program) (n : Nat) (p : Bool × Bool) (q : Bool)
    (h : a n=some (packet p q)) (i : Nat) (u : i<249) :
    sheet a (↑(startAt n p q)+↑i)=(book (index p q)).testBit i := by
  have f := (verified p q).2
  have v := write (d:=(packet p q).2) (m:=(packet p q).1) h
    (140+↑i) (by omega) (by omega)
  rw [←f.2,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and,
    ←Triple.actual,←v]
  congr 1
  unfold startAt origin
  rw [f.1]
  omega

theorem selectedBit (r : Race) :
    r.data=(if r.choice=(false,false) then r.hold.2 else
      if r.choice=(false,true) then r.set.2 else
      if r.choice=(true,false) then r.invert.2 else r.clear.2) := by
  unfold Race.data Race.choice Race.selected Race.kind
  rcases (show r.winner%4=0 ∨ r.winner%4=1 ∨ r.winner%4=2 ∨ r.winner%4=3 by omega)
    with a|a|a|a
  · simp [a,show r.winner%2=0 by omega]
  · simp [a,show r.winner%2=1 by omega]
  · simp [a,show r.winner%2=0 by omega]
  simp [a,show r.winner%2=1 by omega]

theorem selectedCommand (r : Race) (t : Nat) (f : first (sheet r.atSlot) t) :
    Rule30.run (sheet r.atSlot) (t+1) (-322)=
      (if r.choice=(false,false) then r.hold.2 else
       if r.choice=(false,true) then true else
       if r.choice=(true,false) then !r.invert.2 else false) := by
  rw [(r.delivered.2 t f).2.2.2.1,selectedBit]
  cases u : r.choice with
  | mk a b =>
    cases a <;> cases b <;> simp [evaluate,localRule]

end Rule30.WriteChain.Switch.Arrival
