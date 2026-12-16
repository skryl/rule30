import Rule30.DoubleRelayReelStationRefrainTape
import Rule30.WatchHeadCanalRefrainSource

/-! Comparison with the singleton compact Siren. The first five
positive words are literal. The subsequent projection keeps only the
active flag, with no representation of the growing train length. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile
open CyclicScan.Twin (combine)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
  (current original aligned mark)
open Rotor.Front.Pair
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def halted (a : Bool) := Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain.marked a
def capture (x : Row) : List (List Bool) :=
  [firstWord x,middleWord x,added x,doubled x,ready x]

variable {x : Row} {a : Bool}

theorem compact (g : Live x flow 0 idle true) :
    capture x=(List.range 5).map (fun k => (current true (1+k)).tape) := by
  obtain ⟨w,u,v,r,s⟩ := words g
  rw [capture,w,u,v,r,s]
  decide +kernel

theorem compiled (g : Live x flow 0 idle true) :
    capture x=(List.range 5).map (fun k => (original true (4+k)).tape) := by
  rw [compact g]
  apply List.map_congr_left
  exact fun k _ => (Compass.Queue.Tower.Sentry.Canal.Refrain.agrees k).1

private theorem empty (n : Nat) : (original false (4+n)).tape=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4+(n+1)=4+n+1 by omega,original,Compass.Siren.add]
    change (CTS.next (original false (4+n))).tape=[]
    rw [CTS.next,ih]
    exact ih

theorem onward (g : Live x flow 0 (a,false) true) (k : Nat) :
    let z := run x (period*k+66)
    let q := (original a (4+4*k)).tape
    (q≠[] ↔ packet z=Siren.flag ∧ (k=0 ∨ listen z=true)) ∧
    (q≠[] → q=window z (-28) 4++Compass.Siren.render (Compass.Siren.train k)) := by
  dsimp only
  rw [(fields g k).1,(fields g k).2]
  cases a
  · rw [empty]
    by_cases l : k=0
    · simp [l,Siren.flag,noFlag]
    simp [l]
  have e : window (run x (period*k+66)) (-28) 4=Compass.Siren.flag := by
    have d : ∀z : Row,packet z=Siren.flag → window z (-28) 4=Compass.Siren.flag := by
      intro z v
      have p : window z (-28) 4=[z (-28),z (-27),z (-26),z (-25)] := rfl
      simp only [packet,Siren.flag,Prod.mk.injEq] at v
      rw [p,v.1,v.2.1,v.2.2.1,v.2.2.2]
      rfl
    exact d _ (by rw [(fields g k).1];rfl)
  rw [e,(aligned k).2,Compass.Siren.more]
  have u : (Compass.Siren.packet Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain.source
      (k+1) (none::Compass.Siren.train k)).tape=
      Compass.Siren.flag++Compass.Siren.render (Compass.Siren.train k) := rfl
  rw [u]
  simp [Compass.Siren.flag]
  omega

theorem causal (g : Live x flow 0 idle true) (p : Pin) (h : p≠.enable) :
    test x false p 12213 11=false ∧ test x false p period 7=false ∧
    packet (test x false p 12294)=Siren.flag ∧ listen (test x false p 12294)=false := by
  have a := landed p g.ready
  have v := written p g
  rw [show p.effect false=(false,true) by cases p <;> simp_all [Pin.effect]] at a v
  have z : Live (p.returned x) flow 1 idle true := v
  have d := (lowered (p:=(false,true))
    (x:=CyclicScan.Twin.after (p.edit x) 12139 14) (y:=(Feed.restore true).load (tape flow 1)) a).2
  rw [combine] at d
  have r : run (p.edit x) 12147 11=false := (d 0 (by decide)).symm
  have w : p.returned x 7=false := (Prod.mk.inj z.data.read.1).2
  have e : test x false p 12294=run (p.returned x) 66 := by
    rw [test,Pin.change,trial,if_neg (by decide),Pin.returned,←run_add]
    rfl
  rw [e]
  refine ⟨?_,?_,offer z.ready⟩
  · rw [test,Pin.change,trial,if_neg (by decide)]
    exact r
  rw [test,Pin.change,trial,if_neg (by decide)]
  exact w

theorem detectorIff (a : Bool) (r : Row) :
    ((∃t,watch (issue a r) t) ↔ halted a) ∧
    (lamp.eventually (issue a r) ↔ halted a) := by
  have q : halted a ↔ a=true := mark a
  have v : (∃t,event a t) ↔ a=true :=
    ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,0,rfl⟩⟩
  exact ⟨(exists_congr (fun t => (natural a r t).1)).trans (v.trans q.symm),
    (exists_congr (fun t => (natural a r t).2)).trans (v.trans q.symm)⟩

end Rule30.DoubleRelay.Reel.Station.Refrain
