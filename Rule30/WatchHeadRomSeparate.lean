import Rule30.WatchHeadRomArchive

/-!
Spatial registration is intrinsic to the orbit. The highest
15-tick discrepancy is always ray 17. The finite left edge
then registers the total elapsed time. Even after arbitrary
spatial and temporal shifts, distinct inputs cannot produce
the same entire row.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame add)
open Packet Plan.Packed

theorem divider (d : Deck) : Rightmost (frame (seed d) 15) (seed d) 17 := by
  have a : Has (seed d) (0+↑(479:Nat)) 60 wall := link d 0 (Nat.zero_le _)
  have b := Quad.Glider.after ((front d).append a) 15 (m:=479) (by decide)
  let u := evolve (join 1 479 socket wall) 15
  have diff : u.testBit 17≠socket.testBit 17 := by decide +kernel
  constructor
  · exact (show frame (seed d) 15 17≠seed d 17 from by
      have g := b 17 (by decide)
      have p := front d 17 (by decide)
      rw [←show u.testBit 17=frame (seed d) 15 17 from g,
        ←show socket.testBit 17=seed d 17 from p]
      exact diff)
  intro j lo
  by_cases h : 479≤j
  · exact bank d j h
  have c : ∀ i : Fin 461,u.testBit (18+i.val)=socket.testBit (18+i.val) := by decide +kernel
  have g := c ⟨j.toNat-18,by omega⟩
  change u.testBit (18+(j.toNat-18))=socket.testBit (18+(j.toNat-18)) at g
  rw [show 18+(j.toNat-18)=j.toNat by omega] at g
  have z := ((b j.toNat (by omega)).symm.trans g).trans (front d j.toNat (by omega))
  rwa [show (0:Int)+↑j.toNat=j by omega] at z

theorem fixed (d : Deck) (t : Nat) :
    Rightmost (frame (frame (seed d) t) 15) (frame (seed d) t) 17 := by
  rw [←add,Nat.add_comm,add]
  exact Ruler.front (divider d) t

theorem shifted {x y : Row} {k : Int} (h : ∀ i,x i=y (i+k)) (t : Nat) (i : Int) :
    frame x t i=frame y t (i+k) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,h]
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick,ih,ih,ih,
      show i+1+k=i+k+1 by omega,show i+2+k=i+k+2 by omega]

theorem position {d e : Deck} {s t : Nat} {k : Int}
    (h : ∀ i,frame (seed d) s i=frame (seed e) t (i+k)) : k=0 := by
  have a := fixed d s
  have b := fixed e t
  by_cases p : 0<k
  · have z := a.1
    rw [shifted h,h] at z
    exact False.elim (z (b.2 _ (by omega)))
  by_cases n : k<0
  · have z := a.2 (17-k) (by omega)
    rw [shifted h,h,show (17:Int)-k+k=17 by omega] at z
    exact False.elim (b.1 z)
  omega

theorem edge (d : Deck) (s : Nat) : Center.Edge (frame (seed d) s) (-2*↑s) := by
  have h : Center.Edge (seed d) 0 := by
    refine ⟨rfl,fun i hi => ?_⟩
    rw [seed,if_pos hi]
  have g := h.after s
  refine ⟨?_,fun i hi => g.2 _ (by omega)⟩
  rw [frame,show -2*(s:Int)+↑s=0-↑s by omega]
  exact g.1

theorem age {d e : Deck} {s t : Nat} (h : frame (seed d) s=frame (seed e) t) : s=t := by
  have a := edge d s
  have b := edge e t
  rw [h] at a
  by_cases p : s<t
  · have z := a.2 _ (by omega : -2*(t:Int)< -2*(s:Int))
    rw [b.1] at z;contradiction
  by_cases p : t<s
  · have z := b.2 _ (by omega : -2*(s:Int)< -2*(t:Int))
    rw [a.1] at z;contradiction
  omega

theorem upper {d e : Deck} {s : Nat} (h : frame (seed d) s=frame (seed e) s) :
    ∀ i≥0,seed d i=seed e i := by
  intro i a
  have g := congrArg (fun x => frame x (30-s%30) i) h
  dsimp only at g
  rw [←add,←add,reduce (by decide) (reset d) _ _ a,reduce (by decide) (reset e) _ _ a,
    show (s+(30-s%30))%30=0 by omega,Ruler.origin,Ruler.origin] at g
  exact g

theorem separate (p : Nat → Word) (m : Nat) {u v : Word} {s t : Nat} {k : Int}
    (h : ∀ i,frame (seed (program ⟨p,u⟩ m)) s i=frame (seed (program ⟨p,v⟩ m)) t (i+k)) :
    k=0 ∧ s=t ∧ u=v := by
  obtain rfl := position h
  simp only [Int.add_zero] at h
  have g := funext h
  obtain rfl := age g
  exact ⟨rfl,rfl,recover p m (upper g)⟩

end Rule30.HeadRom
