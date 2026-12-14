import Rule30.QuickLibrarySteerAlarm

/-!
Two disjoint sets of initial cells carry the inputs. Four ticks
later the computed AND is the physical direction bit. A one sends
the marker away from the observer forever. A zero returns it to the
observer from arbitrary distance.
-/
namespace Rule30.Quick.Seven.Library.Steer
open Packet Plan.Packed

def First (x : Row) (t : Nat) :=
  alarm.fires (run x t) ∧ ∀ u<t, ¬ alarm.fires (run x u)

theorem First.later {x : Row} {d t : Nat} (quiet : ∀ u<d, ¬ alarm.fires (run x u))
    (h : First (run x d) t) : First x (d+t) := by
  refine ⟨by rw [run_add];exact h.1,?_⟩
  intro u lt
  by_cases s : u<d
  · exact quiet u s
  have a := h.2 (u-d) (by omega)
  rwa [←run_add,show d+(u-d)=u by omega] at a

theorem Quiet.later {x : Row} {d : Nat} (quiet : ∀ u<d, ¬ alarm.fires (run x u))
    (h : ∀ t, ¬ alarm.fires (run (run x d) t)) (u : Nat) : ¬ alarm.fires (run x u) := by
  by_cases s : u<d
  · exact quiet u s
  have a := h (u-d)
  rwa [←run_add,show d+(u-d)=u by omega] at a

namespace Gate

def layout (a b : Bool) :=
  (0x14415285862da:Nat) ^^^ (if a then 0x9b00 else 0) ^^^ (if b then 0x44000 else 0)

theorem disjoint : (0x9b00:Nat) &&& 0x44000=0 := by decide

structure Loaded (x : Row) (j : Int) (a b : Bool) : Prop where
  rail : ∀ i<j-13, x i=wall (j-100) i
  patch : Has x (j-13) 49 (layout a b)

variable {x : Row} {j : Int} {a b : Bool}

theorem Loaded.below (h : Loaded x j a b) (i : Int) (lt : i<j-5) :
    x i=wall (j-100) i := by
  by_cases lo : i<j-13
  · exact h.rail i lo
  let k := (i-(j-13)).toNat
  have p : j-13+↑k=i := by unfold k;omega
  have tab : ∀ a b : Bool, ∀ z : Fin 8,
      (layout a b).testBit z.val=base (87+↑z.val) := by decide +kernel
  have bit := h.patch k (by omega)
  rw [p,tab a b ⟨k,by omega⟩] at bit
  rw [←bit,wall,show i-(j-100)=87+↑k by omega]

theorem Loaded.starts (h : Loaded x j a b) : Present (run x 4) j (a&&b) := by
  have tab : ∀ a b : Bool, agree (9+width (a&&b)) (evolve (layout a b) 4)
      (join 1 9 0x61 (body (a&&b)))=true := by decide +kernel
  have raw := h.patch.after (m:=41) 4 (by decide)
  have limited := raw.replace (by cases a <;> cases b <;> decide) (tab a b)
  obtain ⟨low,reg⟩ := limited.split
  rw [show j-13+↑(4:Nat)+↑(9:Nat)=j by omega] at reg
  refine ⟨?_,reg⟩
  intro i lt
  by_cases lo : i<j-9
  · have eq : run x 4 i=run (wall (j-100)) 4 i :=
      light_cone (fun k _ _ => h.below k (by omega))
    rw [eq,run_wall,show j-100+25*↑(4:Nat)=j by omega]
  have q : ∀ k : Fin 9, (0x61:Nat).testBit k.val=base (↑k.val-9) := by decide
  let k := (i-(j-9)).toNat
  have p : j-13+↑(4:Nat)+↑k=i := by unfold k;omega
  have bit := low k (by omega)
  rw [p,q ⟨k,by omega⟩] at bit
  rw [←bit,wall,show i-j=↑k-9 by omega]

theorem Loaded.direction (h : Loaded x j a b) : run x 4 (j+1)=(a&&b) := h.starts.read.2

theorem Loaded.quiet (h : Loaded x j a b) (far : 19≤j) :
    ∀ t<4, ¬ alarm.fires (run x t) := by
  intro t lt
  apply blank (s:=j-100+25*↑t)
  intro i bound
  rw [←run_wall]
  exact light_cone (fun k _ _ => h.below k (by omega))

theorem Loaded.result {n : Nat} (h : Loaded x (19*↑(n+1)) a b) :
    if a&&b then ∀ t, ¬ alarm.fires (run x t)
    else First x (4+65*(n+1)) := by
  have r := h.starts
  split
  · rename_i on
    rw [on] at r
    exact Quiet.later (h.quiet (by omega)) (never r (by omega))
  · rename_i off
    rw [Bool.eq_false_iff.mpr off] at r
    exact First.later (h.quiet (by omega)) (arrival r)

def station (w : List Bool) : Int := 19*↑((w.drop 2).length+1)
def encode : Encoding where
  left := ⟨List.ofFn (fun i : Fin 137 => base (86-↑i.val)), by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := station w-13
  data w := List.ofFn (fun k : Fin 49 =>
    (layout (w[0]?.getD false) (w[1]?.getD false)).testBit k.val)

theorem encoded (w : List Bool) :
    Loaded (encode.row w) (station w) (w[0]?.getD false) (w[1]?.getD false) := by
  constructor
  · intro i hi
    rw [Encoding.row,if_pos (show i<encode.start w by exact hi),Period.read]
    simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,wall,base]
    congr 2
    omega
  intro k hk
  rw [Encoding.row,if_neg (show ¬station w-13+↑k<encode.start w by
    change ¬station w-13+↑k<station w-13;omega)]
  simp only [encode,List.length_ofFn,show (station w-13+↑k-(station w-13)).toNat=k by omega,
    dif_pos hk,List.get_eq_getElem,List.getElem_ofFn]

theorem programmed (a b : Bool) (w : List Bool) :
    if a&&b then ∀ t, ¬ alarm.fires (run (encode.row (a::b::w)) t)
    else First (encode.row (a::b::w)) (4+65*(w.length+1)) :=
  (encoded (a::b::w)).result (n:=w.length)

theorem nand (a b : Bool) (w : List Bool) :
    alarm.eventually (encode.row (a::b::w)) ↔ !(a&&b)=true := by
  have v := programmed a b w
  split at v
  · rename_i pos
    rw [pos]
    exact ⟨fun ⟨t,h⟩ => False.elim (v t h),fun h => by contradiction⟩
  · rename_i neg
    rw [Bool.eq_false_iff.mpr neg]
    exact ⟨fun _ => rfl,fun _ => ⟨_,v.1⟩⟩

end Gate
end Rule30.Quick.Seven.Library.Steer
