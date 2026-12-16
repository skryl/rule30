import Rule30.TrackNextPath

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackCable (Line Ready Timer Arrival UnitState Aligned Boot Regular divide atSite)
open TrackStripe (Marker Trigger locate Open opened)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

/-- A westbound message from the first low at site zero meets the
packet stream at the unique 001 marker. Arrival there is at 2a.
The final reply travels back to site zero. -/
def Stop (u : Word) (P : CTS.Program) (T : Nat) :=
  ∃p a d,Channel u p ∧ Open u a ∧
    Output (2*a) (fun t => p (a+t)) P d ∧ T=d+body u

theorem physical (u : Word) (P : CTS.Program) (T : Nat) :
    Stop u P T ↔ ∃i t p a d,Marker (input u) i ∧ Trigger u t ∧
      t+(-i).toNat=2*a ∧ Channel u p ∧
      Output (2*a) (fun s => p (a+s)) P d ∧ T=d+(-i).toNat := by
  constructor
  · rintro ⟨p,a,d,w,⟨t,l,v⟩,y,z⟩
    refine ⟨_,t,p,a,d,(locate u _).mpr rfl,l,?_,w,y,?_⟩ <;>
      simp only [edge,Int.neg_neg,show (↑(body u):Int).toNat=body u by omega] <;> assumption
  rintro ⟨i,t,p,a,d,m,l,v,w,y,z⟩
  rw [(locate ..).mp m,edge,Int.neg_neg,show (↑(body u):Int).toNat=body u by omega] at v z
  exact ⟨p,a,d,w,⟨t,l,v⟩,y,z⟩

variable {u : Word} (h : u≠[]) {P : CTS.Program}

include h in
theorem detector (P : CTS.Program) :
    (∃n,Stop u P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,p,a,d,c,f,w,z⟩
    rw [(opened ..).mp f] at w
    rw [view h c] at w
    exact verify h (TrackCable.init h P) w
  intro z
  obtain ⟨p,c⟩ := existsChannel h
  obtain ⟨d,w⟩ := arrive (start:=2*epoch u) h (TrackCable.init h P) z
  exact ⟨_,p,epoch u,d,c,(opened ..).mpr rfl,by rw [view h c];exact w,rfl⟩

include h in
theorem sole {n s : Nat} (v : Stop u P n) (w : Stop u P s) : n=s := by
  obtain ⟨p,a,d,c,f,e,rfl⟩ := v
  obtain ⟨q,b,k,g,j,l,rfl⟩ := w
  rw [(opened ..).mp f] at e
  rw [(opened ..).mp j] at l
  rw [view h c] at e
  rw [view h g] at l
  rw [unique e l]

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    (∃T,Stop (Twin.Fixed.seed p s) Twin.Fixed.program T) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Stop (Twin.Fixed.seed p s) Twin.Fixed.program T :=
  fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Stop (Twin.Fixed.seed p s) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p s) w v,by rintro rfl;exact v⟩⟩



include h in
theorem launchPacket {p : Wire} (g : Channel u p) (j : Nat) (b : Bool) (v : Word) :
    let a := launch j (b::v)
    (p a).fresh=false ∧ (p a).high=b ∧
    Visit u a (depth u (j+1)) ∧
    Stored u a (depth u (j+1)) (raw u (3*2^j) (depth u (j+1))) := by
  have w := (Queue.range j (b::v)).1
  have q := ((receipt h w).mp (g _ w)).2
  have y := delta j b v
  have z := Nat.two_pow_pos j
  have e := rank (indexed j (b::v))
  have f : Visit u (launch j (b::v)) (depth u (j+1)) :=
    (visited h).mpr ⟨w,by rw [e];omega,by rw [e]⟩
  have l := learnedBit h f
  rw [e] at l
  dsimp only
  rw [q,packet,e,if_neg (by omega)]
  exact ⟨rfl,head ..,f,l⟩

theorem active (g : ¬Halts (Two.step p) (Two.stopped p) s) :
    let u := Twin.Fixed.seed p s
    ∀q,Channel u q → ∀k,∃b v,TrackRay.command Twin.Fixed.program u k=b::v ∧
      (q (launch (3*k) (b::v))).high=b ∧
      Visit u (launch (3*k) (b::v)) (depth u (3*k+1)) := by
  dsimp only
  intro q l k
  have v : TrackRay.command Twin.Fixed.program (Twin.Fixed.seed p s) k≠[] :=
    fun z => g ((Twin.Fixed.correct p s).mp ⟨k,z⟩)
  obtain ⟨b,w,f⟩ := List.exists_cons_of_ne_nil v
  have r := launchPacket (nonempty p s) l (3*k) b w
  exact ⟨b,w,f,r.2.1,r.2.2.1⟩

end Rule30.TrackNext
