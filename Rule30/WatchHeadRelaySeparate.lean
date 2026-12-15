import Rule30.WatchHeadRelayInstall

/-!
At a fixed hardware shape, equality of entire lower half-lines
forces equality of the input, all requested program bits and age.
A common time shift of a single lower orbit cannot account for
the represented computations.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open Ruler (frame)
open HeadBeacon (mount)

theorem uniquePrefix {p q : Target} {u v r s : Word} (l : length p=length q)
    (e : payload p u++r=payload q v++s) : track p=track q ∧ u=v := by
  rw [payload,payload,List.append_assoc,List.append_assoc] at e
  have h : (track p).length=(track q).length := by rw [trackLength,trackLength,l]
  have f := congrArg (List.take (track p).length) e
  rw [List.take_append_of_le_length (Nat.le_refl _),
    List.take_append_of_le_length (Nat.le_of_eq h),List.take_length,h,List.take_length] at f
  rw [f] at e
  exact ⟨f,(HeadBeacon.prefixCode (List.append_cancel_left e)).2⟩

theorem recovered {z v : Word} {x y : Row} {s t n : Nat} (a : n≤z.length) (b : n≤v.length)
    (h : ∀ j≤0,frame (mount z x) (s+1) j=frame (mount v y) (t+1) j) :
    z.take n=v.take n := by
  have g := HeadBeacon.locate (z:=z) (v:=v) (x:=x) (y:=y) (s:=s+1) (t:=t+1)
    (fun j u => h j (by unfold HeadBeacon.limit at u;omega))
  rw [←HeadBeacon.decoded z x s n a,←HeadBeacon.decoded v y t n b,←g,
    HeadBeacon.decode,HeadBeacon.decode]
  apply congrArg (Fanout.decodeLeft _)
  unfold HeadBeacon.window
  apply congrArg List.ofFn
  funext i
  have l := HeadBeacon.below z (s+1) i.val (Nat.lt_of_lt_of_le i.isLt a)
  unfold HeadBeacon.cell at l
  exact h _ (by omega)

theorem aligned {p q : Target} {u v : Word} {s t : Nat} (l : length p=length q)
    (h : ∀ j≤0,frame (seed p u (unit p)) (s+1) j=frame (seed q v (unit q)) (t+1) j) :
    track p=track q ∧ u=v ∧ s=t := by
  have r (j : Int) (a : j≤0) :
      frame (mount (payload p u) (shell p (unit p))) (s+1) j=
      frame (mount (payload q v) (shell q (unit q))) (t+1) j := by
    have e := h (j-↑(depth (length p))) (by omega)
    rwa [translated,translated,←l,Int.sub_add_cancel] at e
  have a : track p=track q ∧ u=v := by
    by_cases b : (payload p u).length≤(payload q v).length
    · have e := recovered (Nat.le_refl _) b r
      rw [List.take_length] at e
      have f := List.take_append_drop (payload p u).length (payload q v)
      rw [←e] at f
      exact uniquePrefix (r:=(payload q v).drop (payload p u).length) (s:=[]) l (by rw [List.append_nil];exact f)
    have e := recovered (Nat.le_of_not_ge b) (Nat.le_refl _) r
    rw [List.take_length] at e
    have f := List.take_append_drop (payload q v).length (payload p u)
    rw [e] at f
    exact uniquePrefix (r:=[]) (s:=(payload p u).drop (payload q v).length) l (by rw [List.append_nil];exact f.symm)
  have e := HeadBeacon.locate (z:=payload p u) (v:=payload q v) (x:=shell p (unit p))
    (y:=shell q (unit q)) (s:=s+1) (t:=t+1) (fun j d => r j (by unfold HeadBeacon.limit at d;omega))
  rw [HeadBeacon.tip,HeadBeacon.tip,payloadLength,payloadLength,l,a.2] at e
  exact ⟨a.1,a.2,by omega⟩

theorem separate {p q : Target} {u v : Word} {s t : Nat} (l : length p=length q)
    (w : p.width=q.width)
    (h : ∀ j≤0,frame ((encoding p).row u) s j=frame ((encoding q).row v) t j) :
    u=v ∧ s=t ∧ ∀ i,bit p i=bit q i := by
  simp only [running] at h
  obtain ⟨r,rfl,e⟩ := aligned l h
  have g : rank p u=rank q u := by rw [rank,rank,size,size,w]
  rw [uniform (u:=u) (v:=u) l rfl,g] at e
  refine ⟨rfl,by omega,?_⟩
  intro i
  rw [←residue p i,←residue q i,←instruction p _ (Nat.mod_lt _ (live p)),
    ←instruction q _ (Nat.mod_lt _ (live q)),l,r]

end Rule30.HeadRelay
