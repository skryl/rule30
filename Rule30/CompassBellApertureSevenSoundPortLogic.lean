import Rule30.CompassBellApertureSevenSoundPortLogicChain

/-! A fixed period-13 observation for both settings of one
literal program bit and all four settings of two data bits. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry

variable (p a b : Bool)

theorem readout :
    let c := clock p a b
    let x := code.row [p,a,b]
    x=c.x ∧ c.E=Binary.age 0 [x 40,x 38] ∧
    (∀n,Binary.table c 6 (c.row n)=[x 43,true,false,true,false,true]) ∧
    (alarmBit.eventually x ↔ Ended c) ∧
    (Failed x ↔ empty p a b) ∧
    (Rings x ↔ ¬empty p a b) := by
  intro c x
  have g := result p a b
  rw [show x=c.x from g.1]
  exact ⟨rfl,(rowRead p a b 0).1,fun n=>(rowRead p a b n).2,
    (g.1 ▸ g.2.2.1 : alarmBit.eventually c.x ↔ empty p a b).trans (pathTest p a b).symm,
    g.1 ▸ g.2.2.2⟩

theorem allContacts (e : accepts p a b=true) :
    let c := clock p a b
    let z := index a b
    Break c.x (date p a b) ∧
    Reached c z (duration p a b z) ∧ (source p a b z).tape=[] ∧
    (∀i,0<i → i≤z →
      let t := time p a b i
      let r := c.tap (i+1)+↑t
      let y := Canal.Fork.viewed c (i+1) t 0
      let w := (source p a b i).tape
      t<signal p a b ∧
      Binary.parse c 6 (c.row (duration p a b i)) i w=true ∧
      run c.x t r=w.headD p ∧
      (∀k v,Binary.parse c 6 y k v=false) ∧
      Duo.Veto c.x t r) := by
  intro c z
  refine ⟨(deliver p a b e).2.2.2.2,(terminal p a b e).1,(stops p a b e).2,?_⟩
  intro i l h
  have g := effect p a b e l h
  exact ⟨(exposed p a b e h).2.2.2,g.1,g.2.2⟩

theorem generated :
    let c := clock false true true
    (source false true true 1).tape=[true,false] ∧
    (source false true true 2).tape=[false,true] ∧
    (source false true true 3).tape=[true] ∧
    (source false true true 4).tape=[] ∧
    Duo.Veto c.x 18 56 ∧ Duo.Veto c.x 86 123 ∧ Duo.Veto c.x 110 145 ∧
    Duo.Veto c.x 126 158 ∧ Clear c.x 62 ∧ Break c.x 831 := by
  have h := deliver false true true rfl
  have q (k : Nat) := veto false true true rfl (k:=k)
  exact ⟨rfl,rfl,rfl,rfl,q (k:=1) (by decide) (by decide),q (k:=2) (by decide) (by decide),
    q (k:=3) (by decide) (by decide),q (k:=4) (by decide) (by decide),h.2.1,h.2.2.2.2⟩

theorem active (e : accepts p a b=false) :
    let c := clock p a b
    Rings c.x ∧ (∀n,sample c.x n=true) ∧
    ∀k,∃i n,k≤i ∧ k≤n ∧ Reached c i n ∧ Binary.parse c 6 (c.row n) i [true]=true ∧
      (source p a b (i+1)).tape=[false,true] := by
  have h := ongoing p a b e
  refine ⟨h.2.1,fun n=>(h.2.2 n).1,?_⟩
  intro k
  obtain ⟨i,n,r,s,u,v,w,_⟩ := forever p a b e k
  exact ⟨i,n,r,s,u,v,w⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
