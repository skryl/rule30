import Rule30.WatchHeadCanalSoloTridentBand

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open TrackBeacon (Word queue tip)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
set_option maxHeartbeats 350000

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected

variable {P w : Word} {k H : Nat} (n : Nat)

def dates (d : Nat) := d=30 ∨ d=20 ∨ d=10

theorem loadedModel (P w : Word) (k : Nat) (v : Fin 8)
    (s : Normal k (TrackBeacon.queue P w k)) (t : Nat) (j : Int) (l : 0≤j) :
    let c := device P w k n v
    let i := TrackSingleton.rank k
    Ruler.frame c.x (atTime P w k+t) (c.tap i+j)=
      model (TrackSingleton.base P) k (order P) (sum k (TrackBeacon.queue P w k)) t j := by
  dsimp only
  rw [device,Adapter.same _ _ _ _ _ _ _ _ l]
  exact full _ _ _ _ _ s _ _ l

theorem terminalBand (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    30≤H ∧ ∀d,dates d →
      let k := H-d
      TrackSingleton.rank k=3*H+1 ∧ sum k (TrackBeacon.queue P w k)=2 ∧
      model (TrackSingleton.base P) k (order P)=model (TrackSingleton.base P) (H-30) (order P) := by
  obtain ⟨x,y⟩ := TrackSingleton.train (TrackSingleton.base P) a hP h
  refine ⟨x,?_⟩
  intro d u
  obtain ⟨m,r,_⟩ := y d u
  have v := (y 30 (Or.inl rfl)).2.1
  have e := early h (show H-d+6<H by unfold dates at u;omega)
  exact ⟨r,(equals _ _ _ e).mpr m,uniformBand _ (r.trans v.symm) _⟩

theorem shared (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) (d : Nat) (u : dates d) (v : Fin 8) :
    let c := device P w (H-d) n v
    let r := 3*H+1
    (Alarm c.x ↔ v.val.testBit 2=true) ∧
    ∀b,dates b → ∀t j,0≤j →
      Ruler.frame c.x (atTime P w (H-b)+t) (c.tap r+j)=
        model (TrackSingleton.base P) (H-30) (order P) 2 t j := by
  obtain ⟨x,y⟩ := terminalBand a hP h
  dsimp only
  have e (i : Nat) (f : dates i) := early h (show H-i+6<H by unfold dates at f;omega)
  refine ⟨by rw [alarm _ _ _ _ _ (e d u),(y d u).2.1],?_⟩
  intro b hb t j l
  rw [←(y d u).1,device,Adapter.same _ _ _ _ _ _ _ _ l,(y d u).1,←(y b hb).1]
  have g := full _ _ _ (order P) (e b hb) t j l (q:=TrackSingleton.base P)
  rw [(y b hb).2.1,(y b hb).2.2] at g
  exact g

theorem ordered (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    atTime P w (H-30)+1<atTime P w (H-20) ∧ atTime P w (H-20)+1<atTime P w (H-10) := by
  obtain ⟨x,y⟩ := TrackSingleton.train (TrackSingleton.base P) a hP h
  have e (i : Nat) (f : dates i) := window _ P w (TrackSingleton.power P)
    (k:=H-i) (by intro g;have z := (y i f).2.2;rw [g] at z;cases z)
  have p := e 30 (Or.inl rfl)
  have q := e 20 (Or.inr (Or.inl rfl))
  have r := e 10 (Or.inr (.inr rfl))
  have l := TrackSingleton.times (TrackSingleton.base P) (P:=P) (w:=w) (H-30+1) (H-20) (by omega)
  have m := TrackSingleton.times (TrackSingleton.base P) (P:=P) (w:=w) (H-20+1) (H-10) (by omega)
  exact ⟨Nat.lt_trans p.2 (Nat.lt_trans l q.1),Nat.lt_trans q.2 (Nat.lt_trans m r.1)⟩

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
