# Cross-control work

The Lean constructions and their replays now live in the main project.

* [Two shuttle branches](../../research/quad/shuttle_join/README.md) uses
  [ShuttleCommon](../../Rule30/Quad/ShuttleCommon.lean) and
  [quad_shuttle_join.py](../../research/quad/shuttle_join/quad_shuttle_join.py).
* [A recurring two-source gate](../../research/quad/funnel/README.md) uses
  [FunnelMemory](../../Rule30/Quad/FunnelMemory.lean) and
  [quad_funnel.py](../../research/quad/funnel/quad_funnel.py).
* [Native regression tests](../../tests/python/quad/test_quad_funnel.py) check the
  initial words and physical cones independently of the Lean computation.

The remaining search programs and candidate tables in this directory
are research artifacts outside the build. The temporary files in
`phase/` predate the integrated shuttle detector.
