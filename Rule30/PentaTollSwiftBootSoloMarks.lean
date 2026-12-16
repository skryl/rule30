import Rule30.PentaTollSwiftBootSoloProbe

/-! Independent near and remote markers on the open burst receiver.
All outside sites, including the entire western supply, stay fixed. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

structure Marks where
  base : Nat
  near : Nat
  far : Nat
  pos : 0<near
  sep : near<far

namespace Marks

variable (p : Marks)

def probe (b : Bool) : Probe :=
  ⟨if b then p.base ^^^ 2^p.near else p.base,p.far,by have := p.pos;have := p.sep;omega⟩

def load (a b c : Bool) := (p.probe b).load a c

def Check (n : Nat) (f : Bool → Bool → Bool → Nat → Bool) :=
  ∀b,(p.probe b).Check n (fun a c j => f a b c j)

theorem first (a b c : Bool) : p.load a b c 220=a := (p.probe b).first a c

theorem second (a b c : Bool) :
    p.load a b c (220+↑p.near)=(p.base.testBit p.near ^^ b) := by
  have := p.pos
  have := p.sep
  rw [load,Probe.east _ _ _ _ (by omega)]
  simp only [probe,if_neg (show ¬(220+↑p.near:Int)=220+↑p.far by omega),
    if_pos (show (220+↑p.near:Int)≤220+↑p.far by omega),
    show (220+↑p.near-220:Int).toNat=p.near by omega]
  cases b <;> simp [Nat.testBit_xor,Nat.testBit_two_pow]

theorem third (a b c : Bool) : p.load a b c (220+↑p.far)=c :=
  (p.probe b).second a c

theorem aSite (b c : Bool) (i : Int) : p.load false b c i≠p.load true b c i ↔ i=220 :=
  (p.probe b).aSite c i

theorem bSite (a c : Bool) (i : Int) :
    p.load a false c i≠p.load a true c i ↔ i=220+↑p.near := by
  by_cases k : i=220+↑p.near
  · rw [k,p.second,p.second];simp
  have e : p.load a false c i=p.load a true c i := by
    by_cases l : 220<i
    · rw [load,load,Probe.east _ _ _ _ l,Probe.east _ _ _ _ l]
      simp [probe,Nat.testBit_xor,Nat.testBit_two_pow,show (i-220).toNat≠p.near by omega,
        show p.near≠(i-220).toNat by omega]
    by_cases g : i<220
    · exact direct.western a a ((p.probe false).body c) ((p.probe true).body c) 0 0 i g
    rw [show i=220 by omega,p.first,p.first]
  rw [e]
  simp [k]

theorem cSite (a b : Bool) (i : Int) :
    p.load a b false i≠p.load a b true i ↔ i=220+↑p.far :=
  (p.probe b).bSite a i

variable {p} {n : Nat} {f : Bool → Bool → Bool → Nat → Bool}

theorem Check.values (h : p.Check n f) (a b c : Bool) (j : Nat) (l : j≤n) :
    seen (p.load a b c) j=f a b c j ∧ emit (p.load a b c) j=f a b c j :=
  (h b).trace a c j l

theorem Check.aPath (h : p.Check n f) (b c : Bool) (j : Nat) (l : j<n)
    (e : f false b c j=f true b c j) (r : f false b c (j+1)≠f true b c (j+1)) :
    Direct.Through (p.load false b c) (p.load true b c) 220 j := by
  apply Direct.route j (p.aSite b c)
  · intro i k
    by_cases t : i<220
    · exact direct.western false true ((p.probe b).body c) ((p.probe b).body c) j j i t
    rw [show i=220 by omega]
    exact (h.values false b c j (by omega)).1.trans (e.trans (h.values true b c j (by omega)).1.symm)
  rwa [(h.values false b c (j+1) l).1,(h.values true b c (j+1) l).1]

end Marks
end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
