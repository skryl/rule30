import Rule30.TrackFlagGlideRawLag

/-! Different ramps have at least one blank tick between them.
Only a single intended ramp can affect any pair of consecutive views. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e s d r k t : Nat}

def stamp (p : CTS.Program) (e b : Nat) :=
  let z := label (panel p) e
  if b=3 then P p*beginAt p z
  else P p*day p z (e-base (panel p) z) (decide (b=0))

theorem code (h : Event p e s d) : stamp p e (drop p s)=s := by
  cases h with
  | reset z =>
    have a : label (panel p) (base (panel p) z)=z := valid (room (panel p) z).1
    simp only [reset,stamp,a,if_true]
  | photo z i a l =>
    simp only [photo,stamp,valid l.1]
    rw [slot,Nat.add_sub_cancel_left]
    cases a <;> rfl

theorem clearance (p : CTS.Program) (e : Nat) : 2*(gap p+e+2)≤half p e := by
  have a := Nat.mul_le_mul_left (P p) (square e)
  have b := Nat.mul_le_mul_right e (wide p)
  have c := margin p
  unfold half
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at a
  omega

theorem separated (h : Event p e s d) (g : Event p e r k)
    (y : s≤r+2*(gap p+e+1)+1) (z : r≤s+2*(gap p+e+1)+1) : s=r := by
  have a := clearance p e
  rcases window h with u|u|u <;> rcases window g with v|v|v <;>
    first | omega | exact (code h).symm.trans (by rw [show drop p s=drop p r by omega,code g])

theorem depth (h : Event p e s d) (g : Event p e s k) : d=k := by
  have a := h.label
  have b := g.label
  have x := h.zeroTag
  have y := g.zeroTag
  omega

theorem adjacent (h : Event p e s d) (u : 0<pulse p s d (t+1)) :
    lag p (t+1)=pulse p s d (t+1) ∧ lag p t=pulse p s d t := by
  have m := h.distance
  have y := reach u
  constructor
  · have w := below h (t+1)
    obtain ⟨r,k,g,f⟩ := witness (show 0<lag p (t+1) by omega)
    rw [(covered h u).1] at g
    have l := g.distance
    have z := reach (p:=p) (s:=r) (d:=k) (t:=t+1) (by omega)
    have b := separated h g (by omega) (by omega)
    subst r
    rwa [←depth h g] at f
  have w := below h t
  by_cases v : 0<lag p t
  · obtain ⟨r,k,g,f⟩ := witness v
    have a : 0<pulse p r k t := by omega
    have b := (covered g a).2
    rw [(covered h u).1] at b
    rw [←b] at g
    have l := g.distance
    have z := reach a
    have d' := separated h g (by omega) (by omega)
    subst r
    rwa [←depth h g] at f
  omega

theorem location (h : Event p e s d) :
    path p s=(panel p).source+↑s-↑d ∧
    path p s=path p (s-1)+1-↑(drop p s) := by
  have a : 0<pulse p s d s := by rw [pulse,if_neg (by omega),gap];omega
  have l := h.positive
  have b := less p s
  have f := adjacent (t:=s-1) h (by rwa [Nat.sub_add_cancel l])
  rw [Nat.sub_add_cancel l] at f
  rw [path,path,f.1,f.2,pulse,pulse,if_neg (by omega),if_pos (by omega)]
  have q : (panel p).source=(-2:Int) := rfl
  unfold Queue.stop gap
  omega

end Rule30.TrackFlag.Glide.Raw
