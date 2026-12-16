import Rule30.ForwardLoomBeamPacket

/-! In a diagnostic copy, invert one actual emission at site 7
of an earlier station. The entire exposed region after the delay
agrees with a receiver that had the same site inverted locally. -/
namespace Rule30.ForwardLoom.Beam
open HiddenTile.Holly.Home.Nine

def launch (w p r u : Nat) := Time w p r+u
def arrive (w p u : Nat) := dist w p+u
def patch (y : Row) (w p r u : Nat) :=
  invert (run (source y w p) (launch w p r u)) (loc w r 7)
def trial (y : Row) (w p r u t : Nat) :=
  if t<launch w p r u then run (source y w p) t else run (patch y w p r u) (t-launch w p r u)
def target (y : Row) (u : Nat) := invert (run y u) 7
def vertical (z : Nat → Row) (t : Nat) := ∀k,k<4096 → z (t+k) sensor=beat 0 k

variable {y : Row} {w p r u t : Nat}

theorem gap (w u : Nat) (q : r≤p) : launch w p r u+dist w r=arrive w p u := by
  have := total w q
  unfold launch arrive
  omega

theorem event (y : Row) (w p r u : Nat) (a : launch w p r u≤t) :
    trial y w p r u t=run (patch y w p r u) (t-launch w p r u) :=
  if_neg (by omega)

theorem prior (y : Row) (w u : Nat) (q : r≤p) (a : t+876<arrive w p u) :
    trial y w p r u t sensor=run (source y w p) t sensor := by
  by_cases h : t<launch w p r u
  · rw [trial,if_pos h]
  have e := gap w u q
  rw [event _ _ _ _ _ (by omega)]
  have z : run (source y w p) t =
      run (run (source y w p) (launch w p r u)) (t-launch w p r u) := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
  rw [z]
  apply light_cone
  intro i l _
  rw [patch,invert,if_neg (by unfold loc sensor at *;omega)]

theorem patch.cap (g : Bounded y) (w u : Nat) (q : r≤p) :
    Beam.cap (patch y w p r u) (10-↑(dist w r)+↑u) := by
  intro j l
  have e := gap w u q
  unfold arrive at e
  rw [patch,invert,if_neg (by unfold loc;omega)]
  exact (arrives g w p).2.later _ _ (by omega)

theorem patch.arrival (g : Bounded y) (q : r≤p) (j : Int) (h : ↑u-↑w≤j) :
    run (patch y w p r u) (dist w r) j=target y u j := by
  have e := (patch.cap g w u q).send w r 0 (loc w r j)
    (by unfold loc;omega)
  rw [Nat.zero_add,show loc w r j+↑(dist w r)=j by unfold loc;omega,run] at e
  rw [e,patch,target]
  simp only [invert,show loc w r j=loc w r 7 ↔ j=7 by unfold loc;omega]
  have z : run (source y w p) (launch w p r u) (loc w r j)=run y u j := transfer g q h
  rw [z]

theorem later (g : Bounded y) (q : r≤p) (s : Nat) (j : Int)
    (b : ↑u+↑s-↑w≤j) :
    trial y w p r u (arrive w p u+s) j=run (target y u) s j := by
  have e := gap w u q
  rw [event _ _ _ _ _ (by omega),show arrive w p u+s-launch w p r u=dist w r+s by omega,
    run_add]
  apply light_cone
  intro k l _
  exact patch.arrival g q k (by omega)

theorem effect (g : Bounded y) (q : r≤p) (s : Nat) (b : u+s+4964≤w) :
    let z := trial y w p r u
    (vertical z (arrive w p u+s) ↔ found (target y u) s) ∧
    (detector.fires (z (arrive w p u+s)) ↔ detector.fires (run (target y u) s)) := by
  intro z
  constructor
  · have e (k : Nat) (h : k<4096) : z (arrive w p u+s+k) sensor=
        run (target y u) (s+k) sensor := by
      rw [Nat.add_assoc]
      exact later g q _ _ (by unfold sensor;omega)
    exact ⟨fun h k a => (e k a).symm.trans (h k a),fun h k a => (e k a).trans (h k a)⟩
  rw [fires,fires]
  have e (j : Int) (h : -4180≤j) :
      z (arrive w p u+s) (-784+j)=run (target y u) s (-784+j) :=
    later g q _ _ (by omega)
  exact ⟨fun h j a c => (e j a).symm.trans (h j a c),fun h j a c => (e j a).trans (h j a c)⟩

end Rule30.ForwardLoom.Beam
