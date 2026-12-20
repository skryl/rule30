import Rule30.HiddenFollowPairStore
import Rule30.HiddenSparkCode

/-!
The first matching eastern pair selects a bit of a separate western
tape. It reaches fixed sites 15 then 12, before the fixed 1100110
alarm at sites 2 through 8. The alarm itself reports existence of a
matching pair, regardless of the selected payload bit.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Ruler (frame)
open HiddenBeacon (Word)
open HiddenSpark (hit detector measured)

variable {x : Row} {f g w : Bits} {k t n : Nat}

theorem waiting (c : Relay.Cold x 16 w 0) (h : Quiet x 16 t) :
    Relay.Cold (frame x t) 16 w t := by
  induction t with
  | zero => rw [Ruler.origin];exact c
  | succ t ih =>
    exact (ih (fun i l => h i (by omega))).next (h t (by omega)) (by decide) (by omega)

theorem dark (c : Relay.Cold x 16 w 0) (h : Quiet x 16 t) : ¬hit (run x t) := by
  intro e
  apply HiddenBeacon.quiet (Relay.tags w) t (2-↑t-16)
  intro i l
  have z := waiting c h (2-↑t+↑i) (by omega)
  rw [frame,show (2:Int)-↑t+↑i+↑t=2+↑i by omega,
    show (2:Int)-↑t+↑i-16=2-↑t-16+↑i by omega] at z
  exact z.symm.trans (e i l)

theorem Installed.begins (h : Installed x f g w) (a : Initial f g k) :
    Relay.Warm (frame x (mark k)) 16 w := by
  have q := h.arrival a
  refine ⟨fun i l => ?_,q.2.1⟩
  rw [waiting h.1 q.1 _ l,braid,braid,lane,lane,clock,clock,q.2.2]

theorem Installed.further (h : Installed x f g w) (a : Initial f g k) (n : Nat) :
    Relay.Warm (frame x (mark k+68*n)) (16-78*↑n) (fun i => w (i+n)) := by
  rw [Ruler.add]
  exact (h.begins a).travel n

theorem Installed.capture (h : Installed x f g w) (a : Initial f g k) :
    Relay.Transfer x (date k) 9 (w (address k)) := by
  have s := Relay.serve (h.further a (address k))
  rw [Nat.zero_add,show (16:Int)-78*↑(address k)+↑(mark k+68*address k:Nat)=9 by
    unfold address mark;omega] at s
  exact s

theorem Installed.rings (h : Installed x f g w) (a : Initial f g k) :
    hit (run x (stamp k)) := by
  obtain ⟨i,l,v⟩ := ((h.further a (address k)).strip 50 (by decide)).2
  obtain ⟨m,e⟩ := HiddenSpark.shows _ ⟨i,l⟩
  dsimp only at m e
  rw [←Ruler.add] at v
  intro r b
  rw [←e,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true b,Bool.true_and,
    show (2:Int)+↑r=16-78*↑(address k)-78+↑(21+r:Nat)+↑(stamp k) by
      unfold stamp date mark address;omega,←frame]
  exact v _ (by omega)

theorem Installed.crossing (h : Installed x f g w) (a : Initial f g k)
    (r : t<68) (l : mark k+68*n+t<stamp k) :
    ¬hit (run x (mark k+68*n+t)) := by
  obtain ⟨c,u⟩ := (h.further a n).strip t (Nat.le_of_lt r)
  rw [←Ruler.add] at c u
  let j : Int := 16-78*↑n-78
  let p : Int := 2-↑(mark k+68*n+t:Nat)-j
  intro e
  have b : Word (frame x (mark k+68*n+t)) (j+p) := by
    intro i z
    rw [frame,show j+p+↑i+↑(mark k+68*n+t:Nat)=2+↑i by unfold p;omega]
    exact e i z
  by_cases v : n<9+34*k
  · apply HiddenBeacon.quiet (Relay.tags (Relay.tail (fun i => w (i+n)))) t p
    intro i z
    have y := b i z
    rwa [c _ (by unfold j p mark at *;omega),show j+p+↑i-j=p+↑i by omega] at y
  unfold stamp date address at l
  let d : Fin 8 := ⟨n-(9+34*k),by omega⟩
  have g : p=HiddenSpark.offset d.val t := by unfold HiddenSpark.offset p j d mark;dsimp only;omega
  rw [g] at b
  exact HiddenSpark.excludes c u r d (by unfold d;dsimp only;omega) b

theorem Installed.first (h : Installed x f g w) (a : Initial f g k) :
    detector.fires (run x (stamp k)) ∧ ∀t<stamp k,¬detector.fires (run x t) := by
  refine ⟨(measured _).mpr (h.rings a),fun t l => mt (measured _).mp ?_⟩
  by_cases u : t<mark k
  · exact dark h.1 (fun i r => (h.arrival a).1 i (by omega))
  let n := (t-mark k)/68
  let m := (t-mark k)%68
  have e : t=mark k+68*n+m := by unfold n m;omega
  rw [e]
  exact h.crossing a (by unfold m;omega) (by omega)

theorem Installed.silent (h : Installed x f g w) (q : ∀k,(f k && g k)=false)
    (t : Nat) : ¬detector.fires (run x t) :=
  mt (measured _).mp (dark h.1 (h.quiet q t))

theorem least (q : (f k && g k)=true) : ∃i,Initial f g i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : ∃i,i<k ∧ (f i && g i)=true
    · obtain ⟨i,l,u⟩ := v
      exact ih i l u
    exact ⟨k,q,fun i l => Bool.eq_false_iff.mpr (fun u => v ⟨i,l,u⟩)⟩

theorem intersection (f g w : Bits) :
    detector.eventually (load f g w) ↔ ∃k,(f k && g k)=true := by
  constructor
  · rintro ⟨t,h⟩
    exact Classical.byContradiction fun e => (installed f g w).silent
      (fun k => Bool.eq_false_iff.mpr (fun u => e ⟨k,u⟩)) t h
  rintro ⟨k,h⟩
  obtain ⟨i,a⟩ := least h
  exact ⟨_,((installed f g w).first a).1⟩

theorem second (w : Bits) (a : Initial f g k) :
    let z := load f g w
    run z (1265+2652*k) 15=w (16+34*k) ∧
    run z (1275+2652*k) 12=w (16+34*k) ∧
    detector.fires (run z (1291+2652*k)) ∧
    ∀t<1291+2652*k, ¬detector.fires (run z t) := by
  have h := installed f g w
  have e := h.capture a
  rw [show 1265+2652*k=date k+24 by unfold date mark address;omega,
    show 1275+2652*k=date k+34 by unfold date mark address;omega,
    show 1291+2652*k=stamp k by unfold stamp date mark address;omega]
  exact ⟨e.1,e.2.1,h.first a⟩

theorem causal (w : Bits) (a : Initial f g k) (v : Bool) :
    run (Relay.put (run (load f g w) (1265+2652*k)) 15 v) 10 12=(w (16+34*k) && v) := by
  rw [show 1265+2652*k=date k+24 by unfold date mark address;omega]
  exact ((installed f g w).capture a).2.2 v

end Rule30.HiddenFollow.Pair
