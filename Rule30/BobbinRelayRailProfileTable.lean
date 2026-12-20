import Rule30.BobbinRelayRailProfile

/-!
A checked four-step orbit of vertical profiles. The first three
carries always alternate between labels 1 and 3. Deeper carries store
an independent bit. Every row of each transfer table covers all 27
unknown final triples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Carry
set_option Elab.async false

def digit (d : Nat) : Carry := if d=0 then cold else if d=1 then warm else hot
def line (m : Nat) : Trace :=
  (List.range 16).reverse.map (fun i => digit (m/10^i%10))

def even (v : Bool) := line (if v then 202121002021210 else 202121002021212)
def odd (v : Bool) := line (if v then 2120202212020202 else 2120202212022212)

def extend (t : Trace) (a : State) (q : Signal) :=
  walk (t.drop 3 ++ trits q) (register false a) 36

private theorem digits (q : Carry) : ∃ i : Fin 3,digit i.val=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem evenHead (v : Bool) : even v=trits (key 1) ++ (even v).drop 3 := by
  decide +revert +kernel

theorem oddHead (v : Bool) : odd v=trits (key 3) ++ (odd v).drop 3 := by
  decide +revert +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem cycle (v : Bool) (q : Signal) :
    extend (even v) 3 q=odd v ∧ extend (odd v) 1 q=even (!v) := by
  have e (i j k : Fin 3) (v : Bool) :
      let s : Signal := (digit i.val,digit j.val,digit k.val)
      extend (even v) 3 s=odd v ∧ extend (odd v) 1 s=even (!v) := by
    decide +revert +kernel
  rcases q with ⟨a,b,c⟩
  obtain ⟨i,rfl⟩ := digits a
  obtain ⟨j,rfl⟩ := digits b
  obtain ⟨k,rfl⟩ := digits c
  exact e i j k v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
