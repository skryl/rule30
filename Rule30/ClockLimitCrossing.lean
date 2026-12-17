import Rule30.ClockLimitRoute

/-!
Crossing a fixed position before a deadline. The selected point of
contact depends on the generated delay. The initial placement does
not use that point. A late arrival by at least 1,111 ticks keeps the
entire stationary window inside untouched blocks.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave Block
open Ruler (frame)
open HiddenTile (Strip)

def start (a : List Block) (n : Nat) : Int := ↑(width a)+1401*↑n
def date (base n : Nat) := base+1095*n
def port (a : List Block) (n : Nat) := 17+offset (a++train n)

variable {x : Row} {a : List Block} {s : Bool} {base n d : Nat}

theorem shorter (h : Loaded x (start a n) (a++train n)) (hd : d≤n) :
    Loaded x (start a n) ((a++train (n-d))++train d) := by
  rw [List.append_assoc,←more,show n-d+d=n by omega]
  exact h

theorem timing (a : List Block) (n : Nat) (on : state a s=false) :
    duration (a++train n) s=duration a s+1095*n ∧ state (a++train n) s=false := by
  rw [duration,duration,time_add,state_add,on,(counts n).2.2.1,(counts n).2.2.2,
    Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem position (a : List Block) (n d : Nat) (hd : d≤n) :
    start a n-↑(width (a++train (n-d)))=1401*↑d := by
  rw [start,width_add,(counts (n-d)).1]
  omega

/-- Arrival at the station may take place at any one of the permissible
packet boundaries. No auxiliary information is needed to recognize it. -/
theorem early (h : Loaded x (start a n) (a++train n)) (v : x (start a n+957)=s)
    (on : state a s=false) (hd : d≤n) (whenAt : duration a s+306*d=base) :
    let t := date base n-1401*d
    t≤date base n ∧ Mark (run x t) ↑(date base n) := by
  let t := date base n-1401*d
  have z := segment (shorter h hd) v
  rw [(timing _ _ on).1,(timing _ _ on).2,position _ _ _ hd,
    show duration a s+1095*(n-d)=t by unfold t date;omega] at z
  refine ⟨Nat.sub_le ..,?_⟩
  change Mark (run x t) _
  intro i hi
  have r := z i (by omega)
  rw [frame,show (1401:Int)*↑d+↑i+↑t=↑(date base n)+↑i by unfold t date; omega] at r
  exact r

theorem late (h : Loaded x (start a n) (a++train n)) (v : x (start a n+957)=s)
    (on : state a s=false) (cap : date base n+17 ≤ 1401*n)
    (lateBy : base+1111 ≤ duration a s) {t : Nat} (ht : t≤date base n) :
    ¬Mark (run x t) ↑(date base n) := by
  let r := date base n-t
  let b := depth r
  have small : b≤n := by unfold b depth r;omega
  have bound : t≤duration (a++train (n-b)) s := by
    rw [(timing _ _ on).1]
    unfold b depth r date at *
    omega
  have c := section_ready (shorter h small) v bound
  rw [position _ _ _ small] at c
  intro m
  apply clear c
  intro i hi
  rw [frame,show (r:Int)+↑i+↑t=↑(date base n)+↑i by unfold r;omega]
  exact m i hi

theorem waiting (h : Loaded x (start a n) (a++train n)) (v : x (start a n+957)=s)
    (on : state a s=false) (lt : base<duration a s)
    (t : Nat) (ht : t≤date base n) :
    Strip (frame x t) 0 2 (pair (port a n+t)) := by
  have u : t<duration (a++train n) s := by
    rw [(timing _ _ on).1]
    unfold date at ht; omega
  have f := h.idle v u
  rw [show start a n-↑(width (a++train n))=0 by
    rw [start,width_add,(counts n).1];omega] at f
  exact f

end Rule30.ClockLimit
