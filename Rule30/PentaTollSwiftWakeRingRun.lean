import Rule30.PentaTollSwiftWakeRingStation

/-!
Combine the station and every recurring gate in the unedited row
with the two literal input bits. The times and ray labels below
witness the internal gates. The alarm reads only four fixed sites
every tick and does not consult these witnesses.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {c : ZeroReturn.State} {a b : Bool}

theorem readRun (n : Nat) (a b : Bool) (u : Nat) (j : Int) :
    ray (stage a b false) u j=run (install n a b) (10+u) (↑(distance n)+j-↑(10+u:Nat)) := by
  rw [physical n,ordinary]

noncomputable def Bank.sites {x : Row} (r : Bank x c) (i n u k : Nat) :=
  (↑(distance n):Int)+(r.cell (i+k)).site-↑(10+u:Nat)

noncomputable def Bank.ref {x : Row} (r : Bank x c) (i n u : Nat) :=
  (↑(distance n):Int)+r.tap i-↑(10+u+1:Nat)

def Runs (n : Nat) (r : Bank (stage a b false) c) (i : Nat) :=
  ∃ t p z,Link r i t ∧ ∀ d lo (f : Nat → Bool),∃ m,
    let u := t+gap i*m
    lo≤u ∧ Issued (install n a b) (10+u) (r.sites i n u) (r.ref i n u) d f p z

theorem Bank.runs (n : Nat) (r : Bank (stage a b false) c) (i : Nat) : Runs n r i := by
  obtain ⟨t,p,g,v⟩ := r.carry i
  refine ⟨t,p,ray (stage a b false) (t+1) (r.tap i),g,?_⟩
  intro d lo f
  obtain ⟨m,l,h,w,e,_⟩ := v d (lo+distance n+(r.cell (i+1)).site.toNat) f
  let u := t+gap i*m
  change lo+distance n+(r.cell (i+1)).site.toNat≤u at l
  have order := (r.ordered (show i<i+1 by omega)).2.1
  obtain ⟨j,k,z⟩ := r.near i
  refine ⟨m,by omega,issued _ (10+u) (r.sites i n u) (r.ref i n u) d f p _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · unfold Bank.sites;simp only [Nat.add_zero];omega
  · unfold Bank.sites;omega
  · unfold Bank.sites Bank.ref;simp only [Nat.add_zero];omega
  · unfold Bank.sites Bank.ref;simp only [Nat.add_zero];omega
  · unfold Bank.sites Bank.ref;omega
  · intro q s
    have x := h q s
    rw [Bank.read,readRun n] at x
    exact x
  · rw [Bank.drive,readRun n] at w
    unfold Bank.sites
    rw [show (↑(distance n):Int)+(r.cell (i+1)).site-↑(10+u:Nat)-2=
        ↑(distance n)+((r.cell (i+1)).site-2)-↑(10+u:Nat) by omega]
    exact w
  · rw [readRun n] at e
    unfold Bank.sites
    rw [show (↑(distance n):Int)+(r.cell (i+1)).site-↑(10+u:Nat)-1=
        ↑(distance n)+((r.cell (i+1)).site-1)-↑(10+u:Nat) by omega]
    exact e
  have x := g.stable m
  change ray (stage a b false) (u+1) (r.tap i)=_ at x
  rw [readRun n,←Nat.add_assoc] at x
  exact x

theorem attached (n : Nat) (a b : Bool) (on : (a || b)=true) :
    Reports (run (install n a b)) (distance n+route a b false) ∧
      ∃ s,s≤10 ∧ ∃ r : Bank (stage a b false) (clock (route a b false) s),
        ∀ i,Runs n r i := by
  have v := (existence a b).mpr on
  obtain ⟨s,l,h⟩ := running a b false v
  obtain ⟨r⟩ := bank h rfl
  have g := actual n a b
  rw [Result,if_neg v] at g
  exact ⟨g,s,l,r,fun i => r.runs n i⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
