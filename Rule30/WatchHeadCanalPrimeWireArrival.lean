import Rule30.WatchHeadCanalPrimeWireEffect

/-! The assignment at the sender determines an exact one-bit
value at the distant receiver. Its local context is always one
of two sixteen-bit words, at any positive station distance. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
open Packet

def time (n : Nat) := 1148+129*n
def receive (n : Nat) (w : Chime.Input) := Chime.history n w (time n)
def cold (x : Row) := Lower x 0 4 ∧ Has x 1 16 0x397b
def send (n : Nat) (w : Chime.Input) (v : Bool) := trial (receive n w) 6 v

variable (n : Nat) (w : Chime.Input)

theorem primeAt : contact (receive n Chime.key) 0 := by
  cases n with
  | zero =>
    rw [receive,show time 0=1148 from rfl,←timing]
    exact localPrime 0
  | succ n =>
    rw [receive,Chime.ordinaryRoute]
    have h := (route (Chime.packet (n+1)).2 n).2.1
    rwa [show receiver (site (n+1)) n=0 by unfold receiver site;omega,
      show test 1168 n=time (n+1) by unfold test time;omega] at h

theorem stayed (q : w≠Chime.key) (t : Nat) :
    Lower (Chime.history n w t) (site n) t := by
  rw [Chime.history,Chime.splice]
  split
  · rename_i h
    simpa using ((Chime.field n).1.1 t h).1
  rename_i l
  have a (i : Nat) : Lower (run (Chime.trialRow n w) i) (site n) (170+i) := by
    induction i with
    | zero => rw [Chime.physical];exact lower _ _ _
    | succ i ih => exact ih.next (by simpa using Chime.veto n w q 0 i)
  simpa only [Nat.add_sub_cancel' (by omega : 170≤t)] using a (t-170)

theorem coldAt (l : 0<n) (q : w≠Chime.key) : cold (receive n w) := by
  have p := Fork.westward (stayed n w q (time n)) (n-1)
  rw [show site n-41*↑(n-1:Nat)=41 by unfold site;omega] at p
  have e : Lower (receive n w) 41 3 := p.phase (by unfold time;omega)
  have h : ∀i : Fin 16,(0x397b:Nat).testBit i.val=ground 3 (40-i.val) := by decide +kernel
  refine ⟨e.west,?_⟩
  intro i u
  rw [show (1:Int)+↑i=41-↑(40-i:Nat) by omega,e]
  exact h ⟨i,u⟩

theorem exclusive (l : 0<n) (t : Nat) (q : w≠Chime.key) :
    let y := Chime.history n w t
    t=17+13*((t-17)/13) → n%13=0 → packet 0 y=idle := by
  intro y u g
  have p := Fork.westward (stayed n w q t) (n-1)
  rw [show site n-41*↑(n-1:Nat)=41 by unfold site;omega] at p
  have e : Lower y 41 3 := p.phase (by omega)
  rw [packet,show (0:Int)+4=41-↑(37:Nat) by omega,e,
    show (0:Int)+5=41-↑(36:Nat) by omega,e,
    show (0:Int)+6=41-↑(35:Nat) by omega,e,
    show (0:Int)+7=41-↑(34:Nat) by omega,e,
    show (0:Int)+8=41-↑(33:Nat) by omega,e]
  decide +kernel

theorem signal (l : 0<n) : packet 0 (receive n w)=if w=Chime.key then prime else idle := by
  split
  · rename_i h
    rw [h,readAt (primeAt n).2 (by decide)]
    rfl
  rename_i q
  exact readAt (b:=0) (m:=16) (w:=0x397b) (coldAt n w l q).2 (by decide)

theorem readout :
    accepts (packet 0 (receive n w))=true ∧
    (receive n w 6=false ↔ w=Chime.key) := by
  cases n with
  | zero =>
    rw [receive,show time 0=1148 from rfl,←timing]
    exact ⟨(localControl 0 w).2.1,(localControl 0 w).2.2.1⟩
  | succ n =>
    have h := signal (n+1) w (by omega)
    have v := congrArg (fun p => p.2.2.1) h
    change receive (n+1) w 6=_ at v
    rw [h,v]
    split <;> simp_all [prime,idle,accepts,Watched.Control.Seven.Edge.Sound.Port.permit]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
