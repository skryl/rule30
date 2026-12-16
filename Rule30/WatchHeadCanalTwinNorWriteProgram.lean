import Rule30.WatchHeadCanalTwinNorWriteRead

/-! Run any finite sequence of the 209-tick stations and connect
the surviving live pair directly to the cyclic tag panel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
open Rule30.CyclicScan
open Twin (Bits Update after Station)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

abbrev Instruction := Mode × Update
abbrev Program := List Instruction

def stack : Program → Row
  | [] => tail
  | (m,f)::p => control m f (stack p)

def eval (p : Program) (z : Bits) := p.foldl (fun u op => op.2 u) z
def duration (i : Nat) := 209*i
def site (d : Int) (i : Nat) := d-99*↑i
def start (k n : Nat) := source (duration k) n+23+99*↑k
def atBlock (x : Row) (d : Int) (i : Nat) := after x (duration i) (site d i)
def install (p : Program) (z : Bits) (e : Row) (n : Nat) :=
  view (Twin.attach (stack p) z e) (-start p.length n)
def Loaded (x : Row) (d : Int) (p : Program) (z : Bits) :=
  Station (view x d) (stack p) z

variable {x : Row} {d : Int} {p q : Program} {z : Bits} {op : Instruction}

theorem mounted (p : Program) (z : Bits) (e : Row) (n : Nat) :
    Loaded (install p z e n) (start p.length n) p z := by
  have a : view (install p z e n) (start p.length n)=Twin.attach (stack p) z e := by
    funext j
    rw [install,view,view,show -start p.length n+(start p.length n+j)=j by omega]
  rw [Loaded,a];exact Twin.mounted _ _ _

theorem Loaded.step (h : Loaded x d (op::p) z) :
    Loaded (run x 209) (d-99) p (op.2 z) := by
  obtain ⟨m,f⟩ := op
  have a := Write.step (m:=m) (f:=f) (y:=stack p) h
  have w : after (view x d) 209 (-99)=view (run x 209) (d-99) := by
    funext i
    rw [after,view_run,view,view,view,show d+(-99+i)=d-99+i by omega]
  rw [w] at a
  exact a

theorem Loaded.follow (h : Loaded x d (p++q) z) :
    Loaded (run x (duration p.length)) (site d p.length) q (eval p z) := by
  induction p generalizing x d z with
  | nil => simpa [duration,site,run,eval] using h
  | cons a p ih =>
    rw [List.cons_append] at h
    have g := ih h.step
    rw [←run_add] at g
    rw [List.length_cons,show duration (p.length+1)=209+duration p.length by unfold duration;omega,
      show site d (p.length+1)=site (d-99) p.length by unfold site;omega]
    exact g

theorem Loaded.visible (h : Loaded x d p z) : Shown x d z := by
  simpa only [Shown,view,Int.add_zero] using h.2.atCells

theorem Loaded.report (h : Loaded x d (p++op::q) z) :
    heads (atBlock x d p.length)=consumed op.1 (eval p z) ∧
    appendAt (atBlock x d p.length)=appended op.1 (eval p z) := by
  obtain ⟨m,f⟩ := op
  have a : Station (atBlock x d p.length) (control m f (stack q)) (eval p z) := h.follow
  exact ⟨read a,append a⟩

theorem Loaded.finish {b : Int} (h : Loaded x (b+23+99*↑p.length) p z) :
    Ready (run x (duration p.length)) b (eval p z) := by
  have w := Loaded.follow (p:=p) (q:=[]) (by rw [List.append_nil];exact h)
  rw [site,show b+23+99*↑p.length-99*↑p.length=b+23 by omega] at w
  exact connected w

theorem endPanel (p : Program) (z : Bits) (e : Row) (n : Nat) :
    Ready (run (install p z e n) (duration p.length)) (source (duration p.length) n)
      (eval p z) :=
  (mounted p z e n).finish

theorem result (p : Program) (z : Bits) (e : Row) (n : Nat) :
    Tag.Executes (run (install p z e n)) (duration p.length) n (eval p z) :=
  Tag.execute (natural (endPanel p z e n))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
