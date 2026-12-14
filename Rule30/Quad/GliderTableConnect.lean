import Rule30.Quad.GliderTableSeed
import Rule30.Quad.GliderTableInlet

/-!
A single literal control bit and a following 1 can start the entire
lookup machine. No other properties of the incoming row above these
sites are required.
-/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below rewind)

theorem frontPath (q : Bool) : Reach (front q) (tip q) := by
  cases q
  · exact front0Pass
  exact front1Pass

theorem smallPath (q : Bool) : Reach (small q) (goal q) := by
  have z : Reach joinZero (goal false) := fun {_} {_} => joinZeroPass.seq endZeroPass (by decide) (by decide)
  have u : Reach joinOne (goal true) := fun {_} {_} => joinOnePass.seq endOnePass (by decide) (by decide)
  cases q
  · exact fun {_} {_} => small0Pass.seq z (by decide) (by decide)
  exact fun {_} {_} => small1Pass.seq u (by decide) (by decide)

def prepare (j : Int) (y : Row) :=
  rewind (fun i => (front false).raw.testBit (i-j).toNat) y j 358

def loadIn (j : Int) (gs : Program) :=
  prepare (j-492) (place (j-3245) track (compile (j-3245) gs))

variable {x y : Row} {j : Int} {q : Bool} {gs : Program}

theorem enter (h : Below x (prepare j y) (j+492)) (a : x (j+492)=q)
    (b : x (j+492+1)=true) :
    Has (frame x 358) j 28 (mark q) ∧ Below (frame x 358) y j := by
  have f : Has (prepare j y) j 494 (front false).raw := by
    intro i hi
    rw [prepare,Courier.rewind_high _ _ _ _ _ (by omega),show (j+↑i-j).toNat=i by omega]
  have p : Has x j 492 inlet := by
    intro i hi
    rw [h _ (by omega)]
    exact f.replace (m:=492) (by decide) (by decide +kernel) i hi
  have r : Has x (j+492) 2 (2+q.toNat) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,a]
      cases q <;> decide
    rw [Int.natCast_one,b]
    cases q <;> decide
  obtain ⟨u,v⟩ := frontPath q (p.append r)
  have eq := u.equal (front0Pass f).1 (h.mono (by omega))
  exact ⟨v,fun i hi => (eq i hi).trans (Courier.rewind_low _ _ _ _ _ hi)⟩

theorem launch (h : Below x (place j track y) (j+2753)) (p : Has x (j+2753) 28 (mark q)) :
    Port (frame x 2114) j q ∧ Below (frame x 2114) y j := by
  obtain ⟨a,b⟩ := smallPath q ((loaded h).append p)
  obtain ⟨w,r⟩ := installed j track y
  exact ⟨b,lower h a (carryOn w r.signal).1⟩

theorem connect (h : Below x (loadIn j gs) j) (a : x j=q) (b : x (j+1)=true) :
    Machine (frame x 2472) (j-3245) q gs := by
  rw [loadIn] at h
  have e : j-492+492=j := Int.sub_add_cancel _ _
  obtain ⟨p,r⟩ := enter (j:=j-492) (y:=place (j-3245) track (compile (j-3245) gs))
    (by rwa [e]) (q:=q) (by rwa [e]) (by rwa [e])
  rw [show j-492=j-3245+2753 by omega] at p r
  rw [show 2472=358+2114 by decide,add]
  exact ⟨(launch r p).1,(launch r p).2⟩

end Rule30.Quad.Glider.Table
